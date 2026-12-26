import SafetensorsCodeCert

/-!
Negative control 02 (P1): truncated buffer (`bufLen < 8 + headerLen`) MUST be rejected
by `checkHeaderFraming`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_02_truncated_buffer :
    checkHeaderFraming 128 100 true true = true := by
  decide
