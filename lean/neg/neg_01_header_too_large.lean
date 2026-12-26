import SafetensorsCodeCert

/-!
Negative control 01 (P1): oversized header length (`MAX_HEADER_SIZE + 1`) MUST be rejected
by `checkHeaderFraming`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_01_header_too_large :
    checkHeaderFraming (MAX_HEADER_SIZE + 1) (MAX_HEADER_SIZE + 9) true true = true := by
  decide
