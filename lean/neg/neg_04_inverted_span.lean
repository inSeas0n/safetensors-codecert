import SafetensorsCodeCert

/-!
Negative control 04 (P2): inverted offset span `[8, 4)` (`start > stop`) MUST be rejected
by `checkContiguousSpans`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_04_inverted_span :
    checkContiguousSpans
      [ { nameId := 1, dtype := .U8, shape := [8], span := { start := 0, stop := 8 } },
        { nameId := 2, dtype := .U8, shape := [4], span := { start := 8, stop := 4 } } ] =
      some 4 := by
  decide
