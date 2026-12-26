import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Proofs.Compositional
import SafetensorsCodeCert.BugInjection.Mutants.M02.Witness

/-!
# Mutant M02 Non-Vacuity Separation (`WITNESS_M02_SPAN_OVERLAP_BYPASS`)

Proves universal clean pairwise-disjointness safety `∀ hdr, m02CleanSafe hdr = true`
and strict separation `m02CleanSafe ≠ m02BuggySafe` via `ConstellationCore.BugCert`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M02

open ConstellationCore.CertComb
open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.TensorSpanLayout
open SafetensorsCodeCert.Proofs.Compositional

private theorem checkSpansDisjointBool_complete (spans : List Span)
    (h : SpansPairwiseDisjoint spans) : checkSpansDisjointBool spans = true := by
  induction spans with
  | nil => rfl
  | cons a tl ih =>
    unfold checkSpansDisjointBool checkAllDistinctPairs
    have hhead : checkAll
        (fun b => decide (a.start + (a.stop - a.start) ≤ b.start) ||
                  decide (b.start + (b.stop - b.start) ≤ a.start)) tl = true := by
      apply checkAll_complete
      intro b hb
      cases h.1 b hb with
      | inl hl =>
        have hl' : a.start + (a.stop - a.start) ≤ b.start := hl
        rw [decide_eq_true hl']
        rfl
      | inr hr =>
        have hr' : b.start + (b.stop - b.start) ≤ a.start := hr
        rw [decide_eq_true hr']
        cases decide (a.start + (a.stop - a.start) ≤ b.start) <;> rfl
    have htail : checkSpansDisjointBool tl = true := ih h.2
    rw [hhead]
    exact htail

/-- Universal clean safety: unmodified `validateCheckpoint` guarantees pairwise disjointness. -/
theorem clean_always_safe (hdr : CheckpointHeader) : m02CleanSafe hdr = true := by
  unfold m02CleanSafe
  cases hv : validateCheckpoint hdr with
  | false => rfl
  | true =>
    have hdisj : SpansPairwiseDisjoint (hdr.tensors.map (fun t => t.span)) :=
      (safetensors_header_valid_crown hdr hv).1.2.2.1
    rw [checkSpansDisjointBool_complete _ hdisj]
    rfl

/-- Non-vacuity separation: clean and M02-reverted safety evaluators strictly differ. -/
theorem nonvacuous_separation : m02CleanSafe ≠ m02BuggySafe :=
  clean_ne_buggy_of_bool_witness m02CleanSafe m02BuggySafe witnessM02
    witnessM02_clean_safe witnessM02_buggy_unsafe

/-- Validator separation: `validateCheckpoint ≠ buggyValidateCheckpoint`. -/
theorem validator_separation : validateCheckpoint ≠ buggyValidateCheckpoint :=
  nonvacuous_separates validateCheckpoint buggyValidateCheckpoint witnessM02 (by
    intro heq
    rw [witnessM02_clean_rejects, witnessM02_buggy_accepts] at heq
    exact Bool.noConfusion heq)

end SafetensorsCodeCert.BugInjection.Mutants.M02
