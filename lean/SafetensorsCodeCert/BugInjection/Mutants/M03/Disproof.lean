import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.BugInjection.Mutants.M03.Witness
import SafetensorsCodeCert.BugInjection.Mutants.M03.NonVacuity

/-!
# Mutant M03 Formal Disproof (`WITNESS_M03_SHAPE_OVERFLOW_BYPASS`)

Constructively refutes overflow-free shape sizing safety of the M03-reverted validator
via `ConstellationCore.BugCert.disproof_forall_bool`.
-/

namespace SafetensorsCodeCert.BugInjection.Mutants.M03

open ConstellationCore.BugCert
open SafetensorsCodeCert.Spec

/-- Primary M03 disproof: replacing `checked_mul` with `wrapping_mul` breaks overflow immunity. -/
theorem buggy_not_safe : ¬ (∀ hdr : CheckpointHeader, m03BuggySafe hdr = true) :=
  disproof_forall_bool m03BuggySafe witnessM03 witnessM03_buggy_unsafe

/-- Direct Prop-level disproof against `DtypeShapeByteExact`. -/
theorem buggy_violates_dtype_shape_exact :
    ¬ (∀ hdr : CheckpointHeader,
        buggyValidateCheckpoint hdr = true →
        ∀ t, t ∈ hdr.tensors → DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start)) := by
  intro hall
  have hd := hall witnessM03 witnessM03_buggy_accepts
    { nameId := 1, dtype := .U8, shape := [4294967296, 4294967296], span := { start := 0, stop := 0 } }
    (List.Mem.head [])
  have hgt : USIZE_MAX_64 < shapeProduct [4294967296, 4294967296] := by decide
  exact Nat.not_le.mpr hgt hd.1

end SafetensorsCodeCert.BugInjection.Mutants.M03
