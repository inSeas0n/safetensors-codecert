import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M04.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M04.NonVacuity

/-!
# Mutant M04 Formal Disproof (`WITNESS_M04_TRAILING_PAYLOAD_BYPASS`)

Constructively refutes exact hole-free coverage safety of the M04-reverted validator via
`ConstellationCore.BugCert.disproof_forall_bool`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M04

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Primary M04 disproof: relaxing `!=` to `>` allows trailing polyglot payload smuggling. -/
theorem buggy_not_safe : ¬ (∀ hdr : CheckpointHeader, m04BuggySafe hdr = true) :=
  disproof_forall_bool m04BuggySafe witnessM04 witnessM04_buggy_unsafe

/-- Direct Prop-level disproof against `SpansExactCoverage`. -/
theorem buggy_violates_exact_coverage :
    ¬ (∀ hdr : CheckpointHeader,
        buggyValidateCheckpoint hdr = true →
        SpansExactCoverage (hdr.tensors.map (fun t => t.span))
          (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen))) := by
  intro hall
  have hcov := hall witnessM04 witnessM04_buggy_accepts
  have hne : Int.ofNat 4 ≠ Int.ofNat 12 := by decide
  exact hne hcov

end SafetensorsCodeCert.BugInjection.Mutants.M04
