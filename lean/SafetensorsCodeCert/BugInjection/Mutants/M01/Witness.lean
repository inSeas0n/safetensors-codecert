import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Mutant M01 Witness: Drop `MAX_HEADER_SIZE` Upper Bound (`safetensors/src/tensor.rs:478`)

Mirrors `patches/M01.diff`: drops `if n > MAX_HEADER_SIZE { return Err(HeaderTooLarge); }`,
allowing an attacker-crafted >100 MB header length prefix (`100_000_008` bytes) to bypass
the header-size DoS cap.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M01

open ConstellationCore
open SafetensorsCodeCert.Spec

/-- Reverted framing check omitting `headerLen <= MAX_HEADER_SIZE` (`patches/M01.diff`). -/
def buggyCheckHeaderFraming (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool) : Bool :=
  decide (HEADER_LEN_PREFIX ≤ bufLen) &&
  ByteSec.sliceInBounds HEADER_LEN_PREFIX headerLen bufLen &&
  utf8Valid &&
  jsonValid

/-- Reverted end-to-end validator using `buggyCheckHeaderFraming`. -/
def buggyValidateCheckpoint (hdr : CheckpointHeader) : Bool :=
  if buggyCheckHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
     checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) then
    match checkContiguousSpans hdr.tensors with
    | none => false
    | some bufferEnd =>
      decide (bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen)
  else
    false

/-- Safety property: any accepted checkpoint respects `headerLen <= MAX_HEADER_SIZE`. -/
def m01CleanSafe (hdr : CheckpointHeader) : Bool :=
  !(validateCheckpoint hdr) || decide (hdr.headerLen ≤ MAX_HEADER_SIZE)

def m01BuggySafe (hdr : CheckpointHeader) : Bool :=
  !(buggyValidateCheckpoint hdr) || decide (hdr.headerLen ≤ MAX_HEADER_SIZE)

/-- Concrete exploit witness: `headerLen = 100_000_008 > MAX_HEADER_SIZE` (`100_000_000`),
with `bufLen = 8 + 100_000_008 = 100_000_016` and empty tensor map `{}`. -/
def witnessM01 : CheckpointHeader :=
  { bufLen := 100000016
    rawHeaderLen := 100000008
    headerLen := 100000008
    utf8Valid := true
    jsonValid := true
    hasMeta := false
    tensors := [] }

theorem witnessM01_clean_rejects : validateCheckpoint witnessM01 = false := by decide
theorem witnessM01_buggy_accepts : buggyValidateCheckpoint witnessM01 = true := by decide
theorem witnessM01_clean_safe : m01CleanSafe witnessM01 = true := by decide
theorem witnessM01_buggy_unsafe : m01BuggySafe witnessM01 = false := by decide

end SafetensorsCodeCert.BugInjection.Mutants.M01
