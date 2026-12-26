/-!
# SafetensorsCodeCert Tier-2 Core Types (`huggingface/safetensors v0.8.0`)

Defines the exact 22-variant `Dtype` enum from `safetensors/src/tensor.rs`,
byte-span and tensor-descriptor structures, and pure-`Nat` exact shape product.
Zero Mathlib, zero `Classical.choice`, zero `Quot.sound`.
-/

namespace SafetensorsCodeCert.Spec

/-- Upstream `MAX_HEADER_SIZE` constant from `safetensors/src/tensor.rs:10` (100 MB). -/
def MAX_HEADER_SIZE : Nat := 100000000

/-- Upstream `N_LEN = size_of::<u64>()` constant from `safetensors/src/tensor.rs:11`. -/
def HEADER_LEN_PREFIX : Nat := 8

/-- Exact 64-bit `usize::MAX` (`2^64 - 1`). -/
def USIZE_MAX_64 : Nat := 18446744073709551615

/-- Exact 64-bit modulus (`2^64`) for wrapping-multiplication mutant modeling. -/
def USIZE_MOD_64 : Nat := 18446744073709551616

/-- Reserved key ID representing `"__metadata__"` separated by `HashMetadata`. -/
def META_RESERVED_ID : Nat := 0

/-- Exact 22-variant `Dtype` enum from `huggingface/safetensors v0.8.0` (`tensor.rs`). -/
inductive Dtype where
  | BOOL
  | F4
  | F6_E2M3
  | F6_E3M2
  | U8
  | I8
  | F8_E5M2
  | F8_E4M3
  | F8_E8M0
  | F8_E4M3FNUZ
  | F8_E5M2FNUZ
  | I16
  | U16
  | F16
  | BF16
  | I32
  | U32
  | F32
  | C64
  | F64
  | I64
  | U64
  deriving DecidableEq, Repr

/-- Exact bit width per element matching `Dtype::bitsize` in `safetensors/src/tensor.rs`. -/
def dtypeBitsize : Dtype → Nat
  | .F4 => 4
  | .F6_E2M3 => 6
  | .F6_E3M2 => 6
  | .BOOL => 8
  | .U8 => 8
  | .I8 => 8
  | .F8_E5M2 => 8
  | .F8_E4M3 => 8
  | .F8_E8M0 => 8
  | .F8_E4M3FNUZ => 8
  | .F8_E5M2FNUZ => 8
  | .I16 => 16
  | .U16 => 16
  | .F16 => 16
  | .BF16 => 16
  | .I32 => 32
  | .U32 => 32
  | .F32 => 32
  | .C64 => 64
  | .F64 => 64
  | .I64 => 64
  | .U64 => 64

/-- Wire-format JSON string name matching `Display for Dtype` in `safetensors/src/tensor.rs`. -/
def dtypeName : Dtype → String
  | .BOOL => "BOOL"
  | .F4 => "F4"
  | .F6_E2M3 => "F6_E2M3"
  | .F6_E3M2 => "F6_E3M2"
  | .U8 => "U8"
  | .I8 => "I8"
  | .F8_E5M2 => "F8_E5M2"
  | .F8_E4M3 => "F8_E4M3"
  | .F8_E8M0 => "F8_E8M0"
  | .F8_E4M3FNUZ => "F8_E4M3FNUZ"
  | .F8_E5M2FNUZ => "F8_E5M2FNUZ"
  | .I16 => "I16"
  | .U16 => "U16"
  | .F16 => "F16"
  | .BF16 => "BF16"
  | .I32 => "I32"
  | .U32 => "U32"
  | .F32 => "F32"
  | .C64 => "C64"
  | .F64 => "F64"
  | .I64 => "I64"
  | .U64 => "U64"

/-- Half-open byte offset span `[start, stop)` within the data section. -/
structure Span where
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

/-- Single parsed tensor metadata entry (ordered by `data_offsets`). -/
structure TensorDesc where
  nameId : Nat
  dtype : Dtype
  shape : List Nat
  span : Span
  deriving DecidableEq, Repr

/-- Parsed checkpoint envelope and tensor table for `SafeTensors::read_metadata`. -/
structure CheckpointHeader where
  bufLen : Nat
  rawHeaderLen : Nat
  headerLen : Nat
  utf8Valid : Bool
  jsonValid : Bool
  hasMeta : Bool
  tensors : List TensorDesc
  deriving DecidableEq, Repr

/-- Exact unbounded mathematical element count of a tensor shape. -/
def shapeProduct : List Nat → Nat
  | [] => 1
  | d :: ds => d * shapeProduct ds

end SafetensorsCodeCert.Spec
