import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Proofs.Compositional
import SafetensorsCodeCert.BugInjection.Mutants.M01.Witness

/-!
# Mutant M01 Non-Vacuity Separation (`WITNESS_M01_HEADER_DOS_BYPASS`)

Proves universal clean safety `∀ hdr, m01CleanSafe hdr = true` and strict behavioral
separation `m01CleanSafe ≠ m01BuggySafe` via `ConstellationCore.BugCert`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M01

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.Compositional

/-- Universal clean safety: unmodified `validateCheckpoint` enforces `headerLen <= MAX_HEADER_SIZE`. -/
theorem clean_always_safe (hdr : CheckpointHeader) : m01CleanSafe hdr = true := by
  unfold m01CleanSafe
  cases hv : validateCheckpoint hdr with
  | false => rfl
  | true =>
    have hcap : hdr.headerLen ≤ MAX_HEADER_SIZE :=
      (safetensors_header_valid_crown hdr hv).1.1.2.1
    rw [decide_eq_true hcap]
    rfl

/-- Non-vacuity separation: clean and M01-reverted safety evaluators strictly differ. -/
theorem nonvacuous_separation : m01CleanSafe ≠ m01BuggySafe :=
  clean_ne_buggy_of_bool_witness m01CleanSafe m01BuggySafe witnessM01
    witnessM01_clean_safe witnessM01_buggy_unsafe

/-- Validator separation: `validateCheckpoint ≠ buggyValidateCheckpoint`. -/
theorem validator_separation : validateCheckpoint ≠ buggyValidateCheckpoint :=
  nonvacuous_separates validateCheckpoint buggyValidateCheckpoint witnessM01 (by
    intro heq
    rw [witnessM01_clean_rejects, witnessM01_buggy_accepts] at heq
    exact Bool.noConfusion heq)

end SafetensorsCodeCert.BugInjection.Mutants.M01
