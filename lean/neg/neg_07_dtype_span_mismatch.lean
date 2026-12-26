import SafetensorsCodeCert

/-!
Negative control 07 (P3): shape/span byte-size mismatch (`F32 [2, 2]` = 16 B claimed as 12 B)
MUST be rejected by `checkTensorDtypeShape`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_07_dtype_span_mismatch :
    checkTensorDtypeShape
      { nameId := 1, dtype := .F32, shape := [2, 2], span := { start := 0, stop := 12 } } = true := by
  decide
