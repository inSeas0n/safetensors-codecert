import SafetensorsCodeCert

/-!
Negative control 03 (P2): overlapping tensor spans `[0, 8)` and `[4, 12)` MUST be rejected
by `checkContiguousSpans`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_03_overlapping_spans :
    checkContiguousSpans
      [ { nameId := 1, dtype := .U8, shape := [8], span := { start := 0, stop := 8 } },
        { nameId := 2, dtype := .U8, shape := [8], span := { start := 4, stop := 12 } } ] =
      some 12 := by
  decide
