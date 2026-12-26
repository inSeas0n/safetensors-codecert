import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Proofs.Compositional
import SafetensorsCodeCert.BugInjection.Mutants.M03.Witness

/-!
# Mutant M03 Non-Vacuity Separation (`WITNESS_M03_SHAPE_OVERFLOW_BYPASS`)

Proves universal clean overflow-free safety `∀ hdr, m03CleanSafe hdr = true` and strict
separation `m03CleanSafe ≠ m03BuggySafe` via `ConstellationCore.BugCert`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M03

open ConstellationCore.CertComb
open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.Compositional

/-- Universal clean safety: unmodified `validateCheckpoint` enforces exact overflow-free sizing. -/
theorem clean_always_safe (hdr : CheckpointHeader) : m03CleanSafe hdr = true := by
  unfold m03CleanSafe
  cases hv : validateCheckpoint hdr with
  | false => rfl
  | true =>
    have hall : checkAll exactTensorByteMatch hdr.tensors = true := by
      apply checkAll_complete
      intro t ht
      have hd := (safetensors_header_valid_crown hdr hv).1.2.2.2.2.1 t ht
      unfold exactTensorByteMatch
      dsimp only
      rw [decide_eq_true hd.1, decide_eq_true hd.2.1,
          decide_eq_true hd.2.2.1, decide_eq_true hd.2.2.2]
      rfl
    rw [hall]
    rfl

/-- Non-vacuity separation: clean and M03-reverted safety evaluators strictly differ. -/
theorem nonvacuous_separation : m03CleanSafe ≠ m03BuggySafe :=
  clean_ne_buggy_of_bool_witness m03CleanSafe m03BuggySafe witnessM03
    witnessM03_clean_safe witnessM03_buggy_unsafe

/-- Validator separation: `validateCheckpoint ≠ buggyValidateCheckpoint`. -/
theorem validator_separation : validateCheckpoint ≠ buggyValidateCheckpoint :=
  nonvacuous_separates validateCheckpoint buggyValidateCheckpoint witnessM03 (by
    intro heq
    rw [witnessM03_clean_rejects, witnessM03_buggy_accepts] at heq
    exact Bool.noConfusion heq)

end SafetensorsCodeCert.BugInjection.Mutants.M03
