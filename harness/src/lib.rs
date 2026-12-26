#![forbid(unsafe_code)]

//! `#![forbid(unsafe_code)]` wire-format helpers driving unmodified
//! `huggingface/safetensors v0.8.0` directly across golden vectors and mutant witnesses.

use safetensors::{Dtype, SafeTensorError};

/// Align raw JSON header byte length to an 8-byte boundary (mirroring `prepare()`).
pub fn align_header_len(raw_len: usize) -> usize {
    raw_len.next_multiple_of(8)
}

/// Build a canonical `.safetensors` binary buffer from a JSON header string and data bytes.
pub fn build_wire_buffer(json_header: &str, data: &[u8], pad_to_8: bool) -> Vec<u8> {
    let mut hdr = json_header.as_bytes().to_vec();
    if pad_to_8 {
        let aligned = align_header_len(hdr.len());
        hdr.resize(aligned, b' ');
    }
    let n = hdr.len() as u64;
    let mut out = Vec::with_capacity(8 + hdr.len() + data.len());
    out.extend_from_slice(&n.to_le_bytes());
    out.extend_from_slice(&hdr);
    out.extend_from_slice(data);
    out
}

/// Map a `SafeTensorError` to its canonical variant name for exact reject-vector parity.
pub fn error_variant_name(err: &SafeTensorError) -> &'static str {
    match err {
        SafeTensorError::InvalidHeader(_) => "InvalidHeader",
        SafeTensorError::InvalidHeaderDeserialization(_) => "InvalidHeaderDeserialization",
        SafeTensorError::HeaderTooLarge => "HeaderTooLarge",
        SafeTensorError::HeaderTooSmall => "HeaderTooSmall",
        SafeTensorError::InvalidHeaderLength => "InvalidHeaderLength",
        SafeTensorError::TensorNotFound(_) => "TensorNotFound",
        SafeTensorError::TensorInvalidInfo => "TensorInvalidInfo",
        SafeTensorError::InvalidOffset(_) => "InvalidOffset",
        SafeTensorError::IoError(_) => "IoError",
        SafeTensorError::JsonError(_) => "JsonError",
        SafeTensorError::InvalidTensorView(_, _, _) => "InvalidTensorView",
        SafeTensorError::MetadataIncompleteBuffer => "MetadataIncompleteBuffer",
        SafeTensorError::ValidationOverflow => "ValidationOverflow",
        SafeTensorError::MisalignedSlice => "MisalignedSlice",
    }
}

/// Parse wire dtype string into the live upstream `safetensors::Dtype` enum.
pub fn parse_dtype(name: &str) -> Option<Dtype> {
    match name {
        "BOOL" => Some(Dtype::BOOL),
        "F4" => Some(Dtype::F4),
        "F6_E2M3" => Some(Dtype::F6_E2M3),
        "F6_E3M2" => Some(Dtype::F6_E3M2),
        "U8" => Some(Dtype::U8),
        "I8" => Some(Dtype::I8),
        "F8_E5M2" => Some(Dtype::F8_E5M2),
        "F8_E4M3" => Some(Dtype::F8_E4M3),
        "F8_E8M0" => Some(Dtype::F8_E8M0),
        "F8_E4M3FNUZ" => Some(Dtype::F8_E4M3FNUZ),
        "F8_E5M2FNUZ" => Some(Dtype::F8_E5M2FNUZ),
        "I16" => Some(Dtype::I16),
        "U16" => Some(Dtype::U16),
        "F16" => Some(Dtype::F16),
        "BF16" => Some(Dtype::BF16),
        "I32" => Some(Dtype::I32),
        "U32" => Some(Dtype::U32),
        "F32" => Some(Dtype::F32),
        "C64" => Some(Dtype::C64),
        "F64" => Some(Dtype::F64),
        "I64" => Some(Dtype::I64),
        "U64" => Some(Dtype::U64),
        _ => None,
    }
}
