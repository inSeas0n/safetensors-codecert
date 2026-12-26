#![forbid(unsafe_code)]

//! Live differential parity test driving unmodified `huggingface/safetensors v0.8.0`
//! (`SafeTensors::deserialize` and `SafeTensors::read_metadata`) across all 144 Lean-emitted
//! accept + reject golden vectors (`artifacts/golden_vectors.json`).

use safetensors::SafeTensors;
use safetensors_codecert_harness::{build_wire_buffer, error_variant_name, parse_dtype};
use serde::{Deserialize, Serialize};
use std::path::PathBuf;

#[derive(Debug, Deserialize)]
struct TensorSpec {
    name_id: u64,
    dtype: String,
    shape: Vec<u64>,
    start: u64,
    stop: u64,
}

#[derive(Debug, Deserialize)]
struct GoldenVector {
    id: String,
    category: String,
    expected_accept: bool,
    lean_accept: bool,
    expected_error: String,
    header_override: u64,
    extra_bytes: usize,
    trunc_bytes: usize,
    raw_buf_override: usize,
    utf8_valid: bool,
    json_valid: bool,
    has_meta: bool,
    unpadded: bool,
    special_json: String,
    tensors: Vec<TensorSpec>,
}

#[derive(Debug, Deserialize)]
struct GoldenFile {
    schema_version: String,
    upstream_tag: String,
    upstream_commit: String,
    total_vectors: usize,
    accept_vectors: usize,
    reject_vectors: usize,
    vectors: Vec<GoldenVector>,
}

#[derive(Debug, Serialize)]
struct ParityReceipt {
    schema_version: &'static str,
    upstream_repo: &'static str,
    upstream_tag: String,
    upstream_commit: String,
    forbid_unsafe_code: bool,
    total_vectors: usize,
    checked_vectors: usize,
    accept_vectors: usize,
    reject_vectors: usize,
    matched: usize,
    mismatches: usize,
    agreement_rate: f64,
    pearson_r: f64,
    max_abs_drift: f64,
    zero_day_embargo_triggered: bool,
    status: &'static str,
    mismatch_ids: Vec<String>,
}

fn format_tensor_json(t: &TensorSpec) -> String {
    let shape_str = t
        .shape
        .iter()
        .map(|d| d.to_string())
        .collect::<Vec<_>>()
        .join(",");
    format!(
        "\"t{}\":{{\"dtype\":\"{}\",\"shape\":[{}],\"data_offsets\":[{},{}]}}",
        t.name_id, t.dtype, shape_str, t.start, t.stop
    )
}

fn synthesize_buffer(v: &GoldenVector) -> Vec<u8> {
    if v.raw_buf_override == 99 {
        return Vec::new();
    }
    if v.raw_buf_override > 0 {
        return vec![0u8; v.raw_buf_override];
    }
    if v.header_override > 100_000_000 {
        let mut buf = Vec::with_capacity(16);
        buf.extend_from_slice(&v.header_override.to_le_bytes());
        buf.extend_from_slice(b"{}      ");
        return buf;
    }
    if v.header_override > 0 && v.trunc_bytes > 0 {
        let avail = (v.header_override as usize).saturating_sub(v.trunc_bytes);
        let mut buf = Vec::with_capacity(8 + avail);
        buf.extend_from_slice(&v.header_override.to_le_bytes());
        buf.resize(8 + avail, b' ');
        return buf;
    }
    if !v.utf8_valid {
        let bad_bytes: &[u8] = match v.special_json.as_str() {
            "bad_utf8_ff" => &[0xFF, 0xFE, 0xFD, 0xFC, 0x20, 0x20, 0x20, 0x20],
            "bad_utf8_cont" => &[0x80, 0x81, 0x82, 0x83, 0x20, 0x20, 0x20, 0x20],
            _ => &[0xC0, 0xAF, 0x20, 0x20, 0x20, 0x20, 0x20, 0x20],
        };
        let mut buf = Vec::with_capacity(8 + bad_bytes.len());
        buf.extend_from_slice(&(bad_bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(bad_bytes);
        return buf;
    }
    if !v.json_valid {
        match v.special_json.as_str() {
            "empty_header_zero" => {
                return 0u64.to_le_bytes().to_vec();
            }
            "trunc_json" => return build_wire_buffer("{\"t1\":{\"dtype\":\"U8\"", &[], false),
            "json_array" => return build_wire_buffer("[]", &[], true),
            "json_null" => return build_wire_buffer("null", &[], true),
            "bad_dtype" => {
                return build_wire_buffer(
                    "{\"t1\":{\"dtype\":\"NO_SUCH_DTYPE\",\"shape\":[4],\"data_offsets\":[0,4]}}",
                    &[0u8; 4],
                    true,
                );
            }
            "dup_meta" => {
                return build_wire_buffer(
                    "{\"__metadata__\":{\"a\":\"1\"},\"__metadata__\":{\"b\":\"2\"}}",
                    &[],
                    true,
                );
            }
            "bad_meta_int" => {
                return build_wire_buffer("{\"__metadata__\":{\"k\":123}}", &[], true);
            }
            "bad_meta_array" => {
                return build_wire_buffer("{\"__metadata__\":[1,2]}", &[], true);
            }
            "neg_offset" => {
                return build_wire_buffer(
                    "{\"t1\":{\"dtype\":\"U8\",\"shape\":[4],\"data_offsets\":[-1,4]}}",
                    &[0u8; 4],
                    true,
                );
            }
            "neg_shape" => {
                return build_wire_buffer(
                    "{\"t1\":{\"dtype\":\"U8\",\"shape\":[-4],\"data_offsets\":[0,4]}}",
                    &[0u8; 4],
                    true,
                );
            }
            _ => return build_wire_buffer("{invalid", &[], false),
        }
    }

    let mut entries: Vec<String> = Vec::new();
    if v.has_meta {
        entries.push("\"__metadata__\":{\"format\":\"pt\",\"suite\":\"safetensors-codecert\"}".to_string());
    }
    if v.special_json == "reverse_json_order" {
        for t in v.tensors.iter().rev() {
            entries.push(format_tensor_json(t));
        }
    } else {
        for t in &v.tensors {
            entries.push(format_tensor_json(t));
        }
    }
    let json_header = format!("{{{}}}", entries.join(","));

    let max_end: usize = v
        .tensors
        .iter()
        .map(|t| t.start.max(t.stop) as usize)
        .max()
        .unwrap_or(0);
    let data_len = max_end
        .saturating_add(v.extra_bytes)
        .saturating_sub(v.trunc_bytes);
    let data: Vec<u8> = (0..data_len).map(|i| (i % 251) as u8).collect();
    build_wire_buffer(&json_header, &data, !v.unpadded)
}

fn compute_pearson_r(xs: &[f64], ys: &[f64]) -> f64 {
    let n = xs.len() as f64;
    let mx = xs.iter().sum::<f64>() / n;
    let my = ys.iter().sum::<f64>() / n;
    let mut num = 0.0;
    let mut dx = 0.0;
    let mut dy = 0.0;
    for (&x, &y) in xs.iter().zip(ys.iter()) {
        let ax = x - mx;
        let ay = y - my;
        num += ax * ay;
        dx += ax * ax;
        dy += ay * ay;
    }
    if dx == 0.0 || dy == 0.0 {
        return 0.0;
    }
    num / (dx.sqrt() * dy.sqrt())
}

#[test]
fn test_golden_vectors_live_safetensors_parity() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().expect("harness parent repo root");
    let gv_path = repo_root.join("artifacts").join("golden_vectors.json");
    let raw = std::fs::read_to_string(&gv_path).expect("read artifacts/golden_vectors.json");
    let gf: GoldenFile = serde_json::from_str(&raw).expect("parse golden_vectors.json");

    assert_eq!(gf.schema_version, "safetensors-golden-vectors-v1");
    assert!(gf.total_vectors >= 128, "need >= 128 golden vectors");
    assert_eq!(gf.vectors.len(), gf.total_vectors);

    let mut checked_vectors = 0usize;
    let mut matched = 0usize;
    let mut accept_seen = 0usize;
    let mut reject_seen = 0usize;
    let mut mismatch_ids: Vec<String> = Vec::new();
    let mut lean_bits: Vec<f64> = Vec::with_capacity(gf.total_vectors);
    let mut rust_bits: Vec<f64> = Vec::with_capacity(gf.total_vectors);
    let mut max_abs_drift = 0.0f64;

    for v in &gf.vectors {
        checked_vectors += 1;
        assert_eq!(
            v.expected_accept, v.lean_accept,
            "vector {} internal Lean mismatch",
            v.id
        );
        if v.expected_accept {
            accept_seen += 1;
        } else {
            reject_seen += 1;
        }

        let buf = synthesize_buffer(v);
        let meta_res = SafeTensors::read_metadata(&buf);
        let deser_res = SafeTensors::deserialize(&buf);

        let actual_accept = match (&meta_res, &deser_res) {
            (Ok((hdr_len, meta)), Ok(st)) => {
                if !v.expected_accept {
                    mismatch_ids.push(format!(
                        "{} (cat={}, unexpected Ok on reject vector)",
                        v.id, v.category
                    ));
                    true
                } else {
                    // Verify real runtime outputs match Lean specification (zero echoing!)
                    let mut semantic_ok =
                        st.len() == v.tensors.len() && meta.tensors().len() == v.tensors.len();
                    if v.has_meta {
                        semantic_ok &= meta.metadata().is_some();
                    }
                    if !v.unpadded {
                        semantic_ok &= hdr_len % 8 == 0;
                    }
                    for t in &v.tensors {
                        let tname = format!("t{}", t.name_id);
                        match st.tensor(&tname) {
                            Ok(tv) => {
                                let exp_dt = parse_dtype(&t.dtype);
                                let exp_shape: Vec<usize> =
                                    t.shape.iter().map(|&d| d as usize).collect();
                                let exp_len = t.stop.saturating_sub(t.start) as usize;
                                semantic_ok &= exp_dt == Some(tv.dtype())
                                    && tv.shape() == exp_shape.as_slice()
                                    && tv.data().len() == exp_len;
                            }
                            Err(_) => semantic_ok = false,
                        }
                    }
                    semantic_ok
                }
            }
            (Err(e1), Err(e2)) => {
                let err_name = error_variant_name(e2);
                let err1_name = error_variant_name(e1);
                if v.expected_accept || err_name != v.expected_error || err1_name != v.expected_error {
                    mismatch_ids.push(format!(
                        "{} (cat={}, expected_err={}, got_meta={}, got_deser={})",
                        v.id, v.category, v.expected_error, err1_name, err_name
                    ));
                    // Force mismatch bit so pearson_r / drift catches error-variant mismatches!
                    true
                } else {
                    false
                }
            }
            _ => {
                mismatch_ids.push(format!("{} (read_metadata vs deserialize divergence)", v.id));
                !v.expected_accept
            }
        };

        let lb = if v.lean_accept { 1.0 } else { 0.0 };
        let rb = if actual_accept { 1.0 } else { 0.0 };
        lean_bits.push(lb);
        rust_bits.push(rb);
        let drift = (lb - rb).abs();
        if drift > max_abs_drift {
            max_abs_drift = drift;
        }

        if actual_accept == v.lean_accept {
            matched += 1;
        } else if !mismatch_ids.iter().any(|m| m.starts_with(&v.id)) {
            mismatch_ids.push(format!(
                "{} (cat={}, expected={}, actual={})",
                v.id, v.category, v.lean_accept, actual_accept
            ));
        }
    }

    assert_eq!(checked_vectors, gf.total_vectors);
    assert_eq!(accept_seen, gf.accept_vectors);
    assert_eq!(reject_seen, gf.reject_vectors);

    let mismatches = gf.total_vectors - matched;
    let agreement_rate = matched as f64 / gf.total_vectors as f64;
    let pearson_r = compute_pearson_r(&lean_bits, &rust_bits);
    let passed = mismatches == 0 && mismatch_ids.is_empty() && max_abs_drift == 0.0;
    let zero_day_embargo_triggered = !passed;

    if std::env::var("SAFETENSORS_WRITE_PARITY_RECEIPT").ok().as_deref() == Some("1") {
        let receipt = ParityReceipt {
            schema_version: "safetensors-rust-parity-v1",
            upstream_repo: "https://github.com/huggingface/safetensors",
            upstream_tag: gf.upstream_tag,
            upstream_commit: gf.upstream_commit,
            forbid_unsafe_code: true,
            total_vectors: gf.total_vectors,
            checked_vectors,
            accept_vectors: gf.accept_vectors,
            reject_vectors: gf.reject_vectors,
            matched,
            mismatches,
            agreement_rate,
            pearson_r,
            max_abs_drift,
            zero_day_embargo_triggered,
            status: if passed {
                "PASS_EXACT_PARITY"
            } else {
                "FAIL_PARITY_EMBARGO"
            },
            mismatch_ids: mismatch_ids.clone(),
        };
        let out_path = repo_root.join("artifacts").join("rust_parity_receipt.json");
        let serialized = serde_json::to_string_pretty(&receipt).expect("serialize receipt") + "\n";
        std::fs::write(&out_path, serialized).expect("write rust_parity_receipt.json");
    }

    assert!(
        passed,
        "Live safetensors parity failed ({} mismatches): {:?}",
        mismatches, mismatch_ids
    );
    assert_eq!(agreement_rate, 1.0);
    assert!((pearson_r - 1.0).abs() < 1e-12);
    assert_eq!(max_abs_drift, 0.0);
    assert!(!zero_day_embargo_triggered);
}
