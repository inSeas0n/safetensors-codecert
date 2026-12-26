import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Mutant M03 Witness: Replace `checked_mul` with `wrapping_mul` (`safetensors/src/tensor.rs:675`)

Mirrors `patches/M03.diff`: replacing `try_fold(1usize, usize::checked_mul)` and
`nelements.checked_mul(bitsize)` with `wrapping_mul` allows a forged `shape = [2^32, 2^32]`
(`U8`, `2^64` elements) to wrap mod `2^64` to `0` bytes and pass validation with span `[0, 0)`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M03

open ConstellationCore
open SafetensorsCodeCert.Spec

/-- Reverted wrapping shape-element product modulo `2^64` (`patches/M03.diff`). -/
def buggyShapeProductAux (acc : Nat) : List Nat → Nat
  | [] => acc
  | d :: ds => buggyShapeProductAux (wrappingMul64 acc d) ds

def buggyCheckTensorDtypeShape (t : TensorDesc) : Bool :=
  let nelems := buggyShapeProductAux 1 t.shape
  let nbits := wrappingMul64 nelems (dtypeBitsize t.dtype)
  MemLayout.blockDivisible nbits 8 &&
  decide (t.span.stop - t.span.start = nbits / 8)

def buggyCheckContiguousSpansAux (cur : Nat) : List TensorDesc → Option Nat
  | [] => some cur
  | t :: rest =>
    if decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) &&
       buggyCheckTensorDtypeShape t then
      buggyCheckContiguousSpansAux t.span.stop rest
    else
      none

def buggyValidateCheckpoint (hdr : CheckpointHeader) : Bool :=
  if checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
     checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) then
    match buggyCheckContiguousSpansAux 0 hdr.tensors with
    | none => false
    | some bufferEnd =>
      decide (bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)
  else
    false

/-- Exact unbounded mathematical byte-match check (independent of wrapping). -/
def exactTensorByteMatch (t : TensorDesc) : Bool :=
  let nelems := shapeProduct t.shape
  let nbits := nelems * dtypeBitsize t.dtype
  decide (nelems ≤ USIZE_MAX_64) &&
  decide (nbits ≤ USIZE_MAX_64) &&
  decide (nbits % 8 = 0) &&
  decide (nbits = 8 * (t.span.stop - t.span.start))

def m03CleanSafe (hdr : CheckpointHeader) : Bool :=
  !(validateCheckpoint hdr) || CertComb.checkAll exactTensorByteMatch hdr.tensors

def m03BuggySafe (hdr : CheckpointHeader) : Bool :=
  !(buggyValidateCheckpoint hdr) || CertComb.checkAll exactTensorByteMatch hdr.tensors

/-- Concrete 64-bit wraparound witness: `U8` tensor of shape `[4294967296, 4294967296]`
(`2^32 * 2^32 = 2^64 ≡ 0 mod 2^64`) backed by a 0-byte span `[0, 0)`. -/
def witnessM03 : CheckpointHeader :=
  { bufLen := 88
    rawHeaderLen := 76
    headerLen := 80
    utf8Valid := true
    jsonValid := true
    hasMeta := false
    tensors := [
      { nameId := 1
        dtype := .U8
        shape := [4294967296, 4294967296]
        span := { start := 0, stop := 0 } }
    ] }

theorem witnessM03_clean_rejects : validateCheckpoint witnessM03 = false := by decide
theorem witnessM03_buggy_accepts : buggyValidateCheckpoint witnessM03 = true := by decide
theorem witnessM03_clean_safe : m03CleanSafe witnessM03 = true := by decide
theorem witnessM03_buggy_unsafe : m03BuggySafe witnessM03 = false := by decide

end SafetensorsCodeCert.BugInjection.Mutants.M03
