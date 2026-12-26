#![forbid(unsafe_code)]

//! Live `#![forbid(unsafe_code)]` BugInjection witness tests (`M01`–`M05`) driving
//! unmodified `huggingface/safetensors v0.8.0` directly.
//!
//! On clean pinned `v0.8.0`, all 5 tests PASS (`rc == 0`).
//! When any surgical mutant patch `patches/M0k.diff` is applied in an isolated
//! `TemporaryDirectory()`, the corresponding witness test catches the injected bug
//! and fails loudly with its canonical `WITNESS_M0k_*` token.

use safetensors::{SafeTensorError, SafeTensors};
use safetensors_codecert_harness::build_wire_buffer;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn run_witness(token: &str, body: impl FnOnce() -> Result<(), String>) {
    match catch_unwind(AssertUnwindSafe(body)) {
        Ok(Ok(())) => {}
        Ok(Err(msg)) => panic!("{token}: {msg}"),
        Err(payload) => {
            let detail = if let Some(s) = payload.downcast_ref::<&str>() {
                (*s).to_string()
            } else if let Some(s) = payload.downcast_ref::<String>() {
                s.clone()
            } else {
                "non-string panic payload".to_string()
            };
            panic!("{token}: inner panic triggered by mutant: {detail}");
        }
    }
}

/// M01: Header length cap `MAX_HEADER_SIZE = 100_000_000` must reject >100 MB headers.
#[test]
fn test_witness_m01_header_dos_bypass() {
    run_witness("WITNESS_M01_HEADER_DOS_BYPASS", || {
        let mut violations: Vec<String> = Vec::new();

        // Clause 1 (zero-RAM fast probe): 16-byte buffer claiming 100_000_001-byte header
        // must fail specifically with HeaderTooLarge (not InvalidHeaderLength).
        let mut short_buf = Vec::with_capacity(16);
        short_buf.extend_from_slice(&(100_000_001u64).to_le_bytes());
        short_buf.extend_from_slice(b"{}      ");
        match SafeTensors::read_metadata(&short_buf) {
            Err(SafeTensorError::HeaderTooLarge) => {}
            other => violations.push(format!(
                "clause1: expected Err(HeaderTooLarge) on n=100_000_001 short probe, got {other:?}"
            )),
        }

        // Clause 2 (full acceptance bypass check): 8 + 100_000_008-byte valid-JSON oversized header
        // must be rejected with HeaderTooLarge; dropping MAX_HEADER_SIZE accepts Ok(SafeTensors).
        let oversized_len: usize = 100_000_008;
        let mut full_buf = vec![b' '; 8 + oversized_len];
        full_buf[..8].copy_from_slice(&(oversized_len as u64).to_le_bytes());
        full_buf[8] = b'{';
        full_buf[9] = b'}';
        match SafeTensors::deserialize(&full_buf) {
            Err(SafeTensorError::HeaderTooLarge) => {}
            Ok(st) => violations.push(format!(
                "clause2: oversized >100MB header was silently accepted with {} tensors",
                st.len()
            )),
            Err(other) => violations.push(format!(
                "clause2: expected Err(HeaderTooLarge) on 100_000_008-byte header, got Err({other:?})"
            )),
        }

        if violations.is_empty() {
            Ok(())
        } else {
            Err(format!("({}/2 clauses violated): {}", violations.len(), violations.join("; ")))
        }
    });
}

/// M02: Strict contiguity `s != start` must reject overlapping tensor spans `[0, 8)` & `[4, 12)`.
#[test]
fn test_witness_m02_span_overlap_bypass() {
    run_witness("WITNESS_M02_SPAN_OVERLAP_BYPASS", || {
        let json = concat!(
            "{\"t1\":{\"dtype\":\"U8\",\"shape\":[8],\"data_offsets\":[0,8]},",
            "\"t2\":{\"dtype\":\"U8\",\"shape\":[8],\"data_offsets\":[4,12]}}"
        );
        let buf = build_wire_buffer(json, &[0xABu8; 12], true);
        match SafeTensors::deserialize(&buf) {
            Err(SafeTensorError::InvalidOffset(_)) => Ok(()),
            Ok(st) => Err(format!(
                "overlapping tensors [0,8) & [4,12) were silently accepted ({} tensors aliasing bytes 4..8)",
                st.len()
            )),
            Err(other) => Err(format!(
                "expected Err(InvalidOffset) on overlapping spans, got Err({other:?})"
            )),
        }
    });
}

/// M03: Checked shape multiplication must reject 64-bit wraparound `[2^32, 2^32]` on `[0, 0)`.
#[test]
fn test_witness_m03_shape_overflow_bypass() {
    run_witness("WITNESS_M03_SHAPE_OVERFLOW_BYPASS", || {
        let json = "{\"t1\":{\"dtype\":\"U8\",\"shape\":[4294967296,4294967296],\"data_offsets\":[0,0]}}";
        let buf = build_wire_buffer(json, &[], true);
        match SafeTensors::deserialize(&buf) {
            Err(SafeTensorError::ValidationOverflow) => Ok(()),
            Ok(st) => Err(format!(
                "2^64-element wraparound shape [4294967296, 4294967296] was silently accepted over 0 bytes ({} tensors)",
                st.len()
            )),
            Err(other) => Err(format!(
                "expected Err(ValidationOverflow) on 64-bit wraparound shape, got Err({other:?})"
            )),
        }
    });
}

/// M04: Exact coverage `buffer_end + N_LEN + n != buffer_len` must reject trailing smuggled bytes.
#[test]
fn test_witness_m04_trailing_payload_bypass() {
    run_witness("WITNESS_M04_TRAILING_PAYLOAD_BYPASS", || {
        let json = "{\"t1\":{\"dtype\":\"U8\",\"shape\":[4],\"data_offsets\":[0,4]}}";
        let mut data = vec![1u8, 2, 3, 4];
        data.extend_from_slice(b"SMUGGLED");
        let buf = build_wire_buffer(json, &data, true);
        match SafeTensors::deserialize(&buf) {
            Err(SafeTensorError::MetadataIncompleteBuffer) => Ok(()),
            Ok(st) => Err(format!(
                "checkpoint with 8 trailing smuggled bytes was silently accepted ({} tensors)",
                st.len()
            )),
            Err(other) => Err(format!(
                "expected Err(MetadataIncompleteBuffer) on trailing payload, got Err({other:?})"
            )),
        }
    });
}

/// M05: Inverted offset guard `e < s` must reject `[0, 8)` + `[8, 4)` cleanly with `InvalidOffset`
/// (and never panic with arithmetic underflow in `e - s`).
#[test]
fn test_witness_m05_inverted_offset_bypass() {
    run_witness("WITNESS_M05_INVERTED_OFFSET_BYPASS", || {
        let json = concat!(
            "{\"t1\":{\"dtype\":\"U8\",\"shape\":[8],\"data_offsets\":[0,8]},",
            "\"t2\":{\"dtype\":\"U8\",\"shape\":[4],\"data_offsets\":[8,4]}}"
        );
        let buf = build_wire_buffer(json, &[0u8; 8], true);
        match SafeTensors::deserialize(&buf) {
            Err(SafeTensorError::InvalidOffset(_)) => Ok(()),
            Ok(st) => Err(format!(
                "inverted span [8, 4) was silently accepted ({} tensors)",
                st.len()
            )),
            Err(other) => Err(format!(
                "expected Err(InvalidOffset) on inverted span [8, 4), got Err({other:?})"
            )),
        }
    });
}
