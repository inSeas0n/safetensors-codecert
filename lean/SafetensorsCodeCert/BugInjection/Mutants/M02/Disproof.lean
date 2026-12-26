import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M02.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M02.NonVacuity

/-!
# Mutant M02 Formal Disproof (`WITNESS_M02_SPAN_OVERLAP_BYPASS`)

Constructively refutes pairwise-disjointness safety of the M02-reverted validator via
`ConstellationCore.BugCert.disproof_forall_bool`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M02

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Primary M02 disproof: relaxing `s != start` breaks universal span disjointness. -/
theorem buggy_not_safe : ¬ (∀ hdr : CheckpointHeader, m02BuggySafe hdr = true) :=
  disproof_forall_bool m02BuggySafe witnessM02 witnessM02_buggy_unsafe

/-- Direct Prop-level disproof against `SpansPairwiseDisjoint`. -/
theorem buggy_violates_disjointness :
    ¬ (∀ hdr : CheckpointHeader,
        buggyValidateCheckpoint hdr = true →
        SpansPairwiseDisjoint (hdr.tensors.map (fun t => t.span))) := by
  intro hall
  have hd := hall witnessM02 witnessM02_buggy_accepts
  have hpair := hd.1 { start := 4, stop := 12 } (List.Mem.head [])
  cases hpair with
  | inl hl => exact Nat.not_le.mpr (by decide : 4 < 8) hl
  | inr hr => exact Nat.not_le.mpr (by decide : 0 < 12) hr

end SafetensorsCodeCert.BugInjection.Mutants.M02
