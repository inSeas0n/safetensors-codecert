#![forbid(unsafe_code)]

//! Build script tracking `SAFETENSORS_CODECERT_REBUILD_NONCE` and upstream `tensor.rs`
//! so shared-target isolated `TemporaryDirectory()` mutant runs always recompile against
//! the patched copy without stale cache bleed.

fn main() {
    println!("cargo:rerun-if-env-changed=SAFETENSORS_CODECERT_REBUILD_NONCE");
    println!("cargo:rerun-if-changed=../third_party/safetensors/safetensors/src/tensor.rs");
    println!("cargo:rerun-if-changed=../third_party/safetensors/safetensors/src/slice.rs");
    println!("cargo:rerun-if-changed=../third_party/safetensors/safetensors/src/lib.rs");
}
