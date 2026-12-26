import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel
import SafetensorsCodeCert.Proofs.TensorSpanLayout

/-!
# Mutant M02 Witness: Relax `s != start` to `s > start` (`safetensors/src/tensor.rs:664`)

Mirrors `patches/M02.diff`: relaxing strict contiguity `s != start` to `s > start`
allows overlapping tensor byte spans (`[0, 8)` and `[4, 12)`) to alias bytes `4..8`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M02

open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.TensorSpanLayout

/-- Reverted span cursor allowing `t.span.start <= cur` (overlap) instead of `t.span.start = cur`. -/
def buggyCheckContiguousSpansAux (cur : Nat) : List TensorDesc → Option Nat
  | [] => some cur
  | t :: rest =>
    if decide (t.span.start ≤ cur) && decide (t.span.start ≤ t.span.stop) &&
       checkTensorDtypeShape t then
      buggyCheckContiguousSpansAux t.span.stop rest
    else
      none

def buggyCheckContiguousSpans (tensors : List TensorDesc) : Option Nat :=
  buggyCheckContiguousSpansAux 0 tensors

/-- Reverted validator using `buggyCheckContiguousSpans`. -/
def buggyValidateCheckpoint (hdr : CheckpointHeader) : Bool :=
  if checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
     checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) then
    match buggyCheckContiguousSpans hdr.tensors with
    | none => false
    | some bufferEnd =>
      decide (bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)
  else
    false

/-- Safety property: every accepted checkpoint has pairwise-disjoint tensor spans. -/
def m02CleanSafe (hdr : CheckpointHeader) : Bool :=
  !(validateCheckpoint hdr) || checkSpansDisjointBool (hdr.tensors.map (fun t => t.span))

def m02BuggySafe (hdr : CheckpointHeader) : Bool :=
  !(buggyValidateCheckpoint hdr) || checkSpansDisjointBool (hdr.tensors.map (fun t => t.span))

/-- Concrete overlap witness: `t1 = [0, 8)` and `t2 = [4, 12)` aliasing bytes `4..8`
inside a 12-byte data buffer (`bufLen = 8 + 128 + 12 = 148`). -/
def witnessM02 : CheckpointHeader :=
  { bufLen := 148
    rawHeaderLen := 124
    headerLen := 128
    utf8Valid := true
    jsonValid := true
    hasMeta := false
    tensors := [
      { nameId := 1, dtype := .U8, shape := [8], span := { start := 0, stop := 8 } },
      { nameId := 2, dtype := .U8, shape := [8], span := { start := 4, stop := 12 } }
    ] }

theorem witnessM02_clean_rejects : validateCheckpoint witnessM02 = false := by decide
theorem witnessM02_buggy_accepts : buggyValidateCheckpoint witnessM02 = true := by decide
theorem witnessM02_not_disjoint :
    checkSpansDisjointBool (witnessM02.tensors.map (fun t => t.span)) = false := by decide
theorem witnessM02_clean_safe : m02CleanSafe witnessM02 = true := by decide
theorem witnessM02_buggy_unsafe : m02BuggySafe witnessM02 = false := by decide

end SafetensorsCodeCert.BugInjection.Mutants.M02
