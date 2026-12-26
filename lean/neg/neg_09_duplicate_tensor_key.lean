import SafetensorsCodeCert

/-!
Negative control 09 (P4): duplicate tensor key ID `[1, 1]` MUST be rejected
by `checkUniqueNames`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_09_duplicate_tensor_key :
    checkUniqueNames [1, 1] = true := by
  decide
