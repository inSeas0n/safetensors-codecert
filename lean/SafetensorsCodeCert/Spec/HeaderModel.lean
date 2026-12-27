import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.Types

/-!
# SafetensorsCodeCert Tier-2 Executable Model (`safetensors/src/tensor.rs v0.8.0`)

Faithful Pure-`Init` executable model of `SafeTensors::read_metadata`, `Metadata::validate`,
`Dtype::bitsize`, `usize::checked_mul`, `prepare()` 8-byte alignment padding, and unique
tensor-name / `__metadata__` separation. Reuses `ConstellationCore` pillars directly.
-/

namespace SafetensorsCodeCert.Spec

open ConstellationCore

/-- P1 executable guard mirroring `SafeTensors::read_metadata` header framing checks
(`buffer.get(..8)`, `n <= MAX_HEADER_SIZE`, `buffer.get(8..8+n)`, UTF-8 & JSON parse). -/
def checkHeaderFraming (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool) : Bool :=
  decide (HEADER_LEN_PREFIX ≤ bufLen) &&
  decide (headerLen ≤ MAX_HEADER_SIZE) &&
  ByteSec.sliceInBounds HEADER_LEN_PREFIX headerLen bufLen &&
  utf8Valid &&
  jsonValid

/-- Exact 64-bit `usize::checked_mul` returning `none` iff `a * b > USIZE_MAX_64`.
Uses division-guarded check (`a <= USIZE_MAX_64 / b` when `b > 0`) to stay zero-`Classical.choice`. -/
def checkedMul64 (a b : Nat) : Option Nat :=
  match b with
  | 0 => some 0
  | b' + 1 =>
    if decide (a ≤ USIZE_MAX_64 / (b' + 1)) then
      some (a * (b' + 1))
    else
      none

/-- Wrapping 64-bit multiplication `(a * b) % 2^64` modeling mutant `M03`. -/
def wrappingMul64 (a b : Nat) : Nat :=
  (a * b) % USIZE_MOD_64

/-- Mirror of `info.shape.iter().copied().try_fold(1usize, usize::checked_mul)` (`tensor.rs:675`). -/
def checkCheckedShapeProductAux (acc : Nat) : List Nat → Option Nat
  | [] => some acc
  | d :: ds =>
    match checkedMul64 acc d with
    | none => none
    | some acc' => checkCheckedShapeProductAux acc' ds

def checkCheckedShapeProduct (shape : List Nat) : Option Nat :=
  checkCheckedShapeProductAux 1 shape

/-- Mirror of `Metadata::validate` per-tensor shape * dtype byte-size check (`tensor.rs:675-692`).
Uses `ConstellationCore.MemLayout.blockDivisible` for the `nbits % 8 == 0` sub-byte guard. -/
def checkTensorDtypeShape (t : TensorDesc) : Bool :=
  match checkCheckedShapeProduct t.shape with
  | none => false
  | some nelems =>
    match checkedMul64 nelems (dtypeBitsize t.dtype) with
    | none => false
    | some nbits =>
      MemLayout.blockDivisible nbits 8 &&
      decide (t.span.stop - t.span.start = nbits / 8)

/-- Mirror of `Metadata::validate` contiguous offset loop (`s != start || e < s`, `tensor.rs:661-693`). -/
def checkContiguousSpansAux (cur : Nat) : List TensorDesc → Option Nat
  | [] => some cur
  | t :: rest =>
    if decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) &&
       checkTensorDtypeShape t then
      checkContiguousSpansAux t.span.stop rest
    else
      none

def checkContiguousSpans (tensors : List TensorDesc) : Option Nat :=
  checkContiguousSpansAux 0 tensors

/-- Mirror of `prepare()` 8-byte header alignment (`metadata_buf.len().next_multiple_of(8)`). -/
def alignHeaderLen (rawLen : Nat) : Nat :=
  MemLayout.alignPad rawLen HEADER_LEN_PREFIX

/-- Certified unique tensor-name table & `"__metadata__"` key separation check using
`ConstellationCore.CertComb.checkAll` and `checkAllDistinctPairs`. -/
def checkUniqueNames (names : List Nat) : Bool :=
  CertComb.checkAll (fun n => decide (n ≠ META_RESERVED_ID)) names &&
  CertComb.checkAllDistinctPairs (fun a b => decide (a ≠ b)) names

/-- End-to-end validator mirroring `SafeTensors::read_metadata` + `Metadata::validate`
+ exact trailing-byte rejection `buffer_end + N_LEN + n == buffer_len` (`tensor.rs:494`). -/
def validateCheckpoint (hdr : CheckpointHeader) : Bool :=
  if checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
     checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) then
    match checkContiguousSpans hdr.tensors with
    | none => false
    | some bufferEnd =>
      decide (bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)
  else
    false

/-- Exact data-section byte length `bufLen - (8 + headerLen)`. -/
def checkpointDataLen (hdr : CheckpointHeader) : Nat :=
  hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)

/-- Check whether `hdr`'s raw header is 8-byte aligned as emitted by `safetensors::serialize`. -/
def checkSerializedHeaderAligned (hdr : CheckpointHeader) : Bool :=
  decide (hdr.headerLen = alignHeaderLen hdr.rawHeaderLen)

/-- P2d CertComb Bridge: explicit boolean distinct-pair disjointness checker (placed in `Spec`
for Palomar Kernel #6 `#trusted_closure` compliance). -/
def checkSpansDisjointBool (spans : List Span) : Bool :=
  CertComb.checkAllDistinctPairs
    (fun a b => decide (a.start + (a.stop - a.start) ≤ b.start) ||
                decide (b.start + (b.stop - b.start) ≤ a.start))
    spans

end SafetensorsCodeCert.Spec
