import SafetensorsCodeCert

/-!
Negative control 05 (P2): trailing unreferenced smuggled bytes (`bufLen = 8 + 72 + 4 + 8 = 92`)
MUST be rejected by `validateCheckpoint`. This false claim must fail kernel verification via `decide`.
-/

open SafetensorsCodeCert.Spec

theorem neg_05_trailing_payload :
    validateCheckpoint
      { bufLen := 92
        rawHeaderLen := 68
        headerLen := 72
        utf8Valid := true
        jsonValid := true
        hasMeta := false
        tensors := [
          { nameId := 1, dtype := .U8, shape := [4], span := { start := 0, stop := 4 } }
        ] } = true := by
  decide
