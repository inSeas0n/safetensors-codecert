import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M05.Witness

/-!
# Mutant M05 Non-Vacuity Separation (`WITNESS_M05_INVERTED_OFFSET_BYPASS`)

Proves universal clean offset-monotonicity safety `∀ ts, m05CleanSafe ts = true` and strict
separation `m05CleanSafe ≠ m05BuggySafe` via `ConstellationCore.BugCert`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M05

open ConstellationCore.CertComb
open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

private theorem checkSpanOffsetsOrderAux_monotone (tensors : List TensorDesc) :
    ∀ cur, checkSpanOffsetsOrderAux cur tensors = true → allSpansMonotone tensors = true := by
  induction tensors with
  | nil =>
    intro _ _
    rfl
  | cons hd tl ih =>
    intro cur h
    cases hcond : (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop)) with
    | false =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop))
              then checkSpanOffsetsOrderAux hd.span.stop tl else false) = true at h
      rw [hcond] at h
      exact Bool.noConfusion h
    | true =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop))
              then checkSpanOffsetsOrderAux hd.span.stop tl else false) = true at h
      rw [hcond] at h
      have hLe : decide (hd.span.start ≤ hd.span.stop) = true := bool_and_right hcond
      have hTail : allSpansMonotone tl = true := ih hd.span.stop h
      show (decide (hd.span.start ≤ hd.span.stop) && allSpansMonotone tl) = true
      rw [hLe, hTail]
      rfl

/-- Universal clean safety: unmodified `checkSpanOffsetsOrder` guarantees `start <= stop`. -/
theorem clean_always_safe (tensors : List TensorDesc) : m05CleanSafe tensors = true := by
  unfold m05CleanSafe
  cases h : checkSpanOffsetsOrder tensors with
  | false => rfl
  | true =>
    rw [checkSpanOffsetsOrderAux_monotone tensors 0 h]
    rfl

/-- Non-vacuity separation: clean and M05-reverted offset gates strictly differ. -/
theorem nonvacuous_separation : m05CleanSafe ≠ m05BuggySafe :=
  clean_ne_buggy_of_bool_witness m05CleanSafe m05BuggySafe witnessM05
    witnessM05_clean_safe witnessM05_buggy_unsafe

/-- Gate separation: `checkSpanOffsetsOrder ≠ buggySpanOffsetsOrder`. -/
theorem validator_separation : checkSpanOffsetsOrder ≠ buggySpanOffsetsOrder :=
  nonvacuous_separates checkSpanOffsetsOrder buggySpanOffsetsOrder witnessM05 (by
    intro heq
    rw [witnessM05_clean_rejects, witnessM05_buggy_accepts] at heq
    exact Bool.noConfusion heq)

end SafetensorsCodeCert.BugInjection.Mutants.M05
