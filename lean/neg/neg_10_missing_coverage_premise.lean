import SafetensorsCodeCert

/-!
Negative control 10 (P5): checkpoint with an unreferenced 4-byte gap between `[0, 4)` and `[8, 12)`
MUST fail `validateCheckpoint` (missing gap-free coverage premise). Must fail kernel verification.
-/

open SafetensorsCodeCert.Spec

theorem neg_10_missing_coverage_premise :
    validateCheckpoint
      { bufLen := 148
        rawHeaderLen := 124
        headerLen := 128
        utf8Valid := true
        jsonValid := true
        hasMeta := false
        tensors := [
          { nameId := 1, dtype := .U8, shape := [4], span := { start := 0, stop := 4 } },
          { nameId := 2, dtype := .U8, shape := [4], span := { start := 8, stop := 12 } }
        ] } = true := by
  decide
