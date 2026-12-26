import SafetensorsCodeCert

/-!
Negative control 08 (P4): scalar `F32` (`shape = []`, 4 bytes) given an 8-byte span `[0, 8)`
MUST be rejected by `checkTensorDtypeShape`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_08_scalar_span_mismatch :
    checkTensorDtypeShape
      { nameId := 1, dtype := .F32, shape := [], span := { start := 0, stop := 8 } } = true := by
  decide
