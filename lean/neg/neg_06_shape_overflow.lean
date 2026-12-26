import SafetensorsCodeCert

/-!
Negative control 06 (P3): 64-bit shape product wraparound `[2^32, 2^32]` MUST be rejected
by `checkCheckedShapeProduct`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_06_shape_overflow :
    checkCheckedShapeProduct [4294967296, 4294967296] = some 0 := by
  decide
