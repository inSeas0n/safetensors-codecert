import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M05.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M05.NonVacuity

/-!
# Mutant M05 Formal Disproof (`WITNESS_M05_INVERTED_OFFSET_BYPASS`)

Constructively refutes span-monotonicity safety of the M05-reverted offset gate via
`ConstellationCore.BugCert.disproof_forall_bool`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M05

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Primary M05 disproof: dropping `e < s` allows inverted spans `[8, 4)` to bypass the offset gate. -/
theorem buggy_not_safe : ¬ (∀ tensors : List TensorDesc, m05BuggySafe tensors = true) :=
  disproof_forall_bool m05BuggySafe witnessM05 witnessM05_buggy_unsafe

/-- Direct Prop-level disproof against `SpanBoundsAndMonotone` monotonicity (`start <= stop`). -/
theorem buggy_violates_span_monotone :
    ¬ (∀ tensors : List TensorDesc,
        buggySpanOffsetsOrder tensors = true →
        ∀ t, t ∈ tensors → t.span.start ≤ t.span.stop) := by
  intro hall
  have hle := hall witnessM05 witnessM05_buggy_accepts
    { nameId := 2, dtype := .U8, shape := [4], span := { start := 8, stop := 4 } }
    (List.Mem.tail _ (List.Mem.head []))
  exact Nat.not_le.mpr (by decide : 4 < 8) hle

end SafetensorsCodeCert.BugInjection.Mutants.M05
