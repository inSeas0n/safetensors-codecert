import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Mutant M04 Witness: Relax Exact End Check to `<=` (`safetensors/src/tensor.rs:494`)

Mirrors `patches/M04.diff`: relaxing `if buffer_end + N_LEN + n != buffer_len` to
`if buffer_end + N_LEN + n > buffer_len` permits arbitrary unreferenced trailing
polyglot payload bytes appended after the last tensor.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M04

open SafetensorsCodeCert.Spec

/-- Exact natural sum of tensor span byte lengths. -/
def natSpanSum : List TensorDesc → Nat
  | [] => 0
  | t :: rest => (t.span.stop - t.span.start) + natSpanSum rest

/-- Reverted validator relaxing `bufferEnd + 8 + headerLen = bufLen` to `<=` (`patches/M04.diff`). -/
def buggyValidateCheckpoint (hdr : CheckpointHeader) : Bool :=
  if checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
     checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) then
    match checkContiguousSpans hdr.tensors with
    | none => false
    | some bufferEnd =>
      decide (bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen ≤ hdr.bufLen)
  else
    false

/-- Safety property: every accepted checkpoint leaves zero unreferenced trailing bytes. -/
def m04CleanSafe (hdr : CheckpointHeader) : Bool :=
  !(validateCheckpoint hdr) ||
    decide (natSpanSum hdr.tensors + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)

def m04BuggySafe (hdr : CheckpointHeader) : Bool :=
  !(buggyValidateCheckpoint hdr) ||
    decide (natSpanSum hdr.tensors + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)

/-- Concrete trailing-smuggling witness: 1 valid `U8 [4]` tensor `[0, 4)` (`headerLen = 72`),
with 8 extra unreferenced trailing bytes (`bufLen = 8 + 72 + 4 + 8 = 92`). -/
def witnessM04 : CheckpointHeader :=
  { bufLen := 92
    rawHeaderLen := 68
    headerLen := 72
    utf8Valid := true
    jsonValid := true
    hasMeta := false
    tensors := [
      { nameId := 1, dtype := .U8, shape := [4], span := { start := 0, stop := 4 } }
    ] }

theorem witnessM04_clean_rejects : validateCheckpoint witnessM04 = false := by decide
theorem witnessM04_buggy_accepts : buggyValidateCheckpoint witnessM04 = true := by decide
theorem witnessM04_clean_safe : m04CleanSafe witnessM04 = true := by decide
theorem witnessM04_buggy_unsafe : m04BuggySafe witnessM04 = false := by decide

end SafetensorsCodeCert.BugInjection.Mutants.M04
