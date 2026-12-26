import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel
import SafetensorsCodeCert.Proofs.HeaderFraming
import SafetensorsCodeCert.Proofs.TensorSpanLayout
import SafetensorsCodeCert.Proofs.DtypeShapeOverflow
import SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors

/-!
# Structural Non-Vacuity Inhabitants (`ESC-05` Witness Module)

Provides concrete, executable inhabitants exercising all 4 pillars simultaneously:
multi-tensor checkpoint containing an `F32` `[2, 2]` weight matrix, a sub-byte `F4` `[1, 2]`
packed tensor, a scalar `I64` `[]` tensor, and a zero-element `U8` `[0, 4]` empty tensor,
with 8-byte aligned header framing and separated `"__metadata__"`.
Strictly `0` axioms (`[]`).
-/

namespace SafetensorsCodeCert.Proofs.NonVacuity

open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.HeaderFraming
open SafetensorsCodeCert.Proofs.TensorSpanLayout
open SafetensorsCodeCert.Proofs.DtypeShapeOverflow
open SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors

/-- Concrete 4-tensor valid checkpoint inhabiting all 4 formal pillars simultaneously:
- `t1`: `F32` `[2, 2]` -> `16` bytes `[0, 16)`
- `t2`: `F4` `[1, 2]` -> `1` byte `[16, 17)` (sub-byte 4-bit aligned)
- `t3`: `I64` `[]` (scalar) -> `8` bytes `[17, 25)`
- `t4`: `U8` `[0, 4]` (zero-element empty) -> `0` bytes `[25, 25)`
Total data = `25` bytes; raw header = `211` bytes -> aligned header = `216` bytes;
`bufLen = 8 + 216 + 25 = 249`. -/
def concreteValidCheckpoint : CheckpointHeader :=
  { bufLen := 249
    rawHeaderLen := 211
    headerLen := 216
    utf8Valid := true
    jsonValid := true
    hasMeta := true
    tensors := [
      { nameId := 1, dtype := .F32, shape := [2, 2], span := { start := 0, stop := 16 } },
      { nameId := 2, dtype := .F4,  shape := [1, 2], span := { start := 16, stop := 17 } },
      { nameId := 3, dtype := .I64, shape := [],     span := { start := 17, stop := 25 } },
      { nameId := 4, dtype := .U8,  shape := [0, 4], span := { start := 25, stop := 25 } }
    ] }

/-- Concrete checkpoint passes the full executable Tier-2 validator (`validateCheckpoint`). -/
theorem concreteValidCheckpoint_validates :
    validateCheckpoint concreteValidCheckpoint = true := by
  decide

/-- Concrete checkpoint has 8-byte aligned serialized header (`alignHeaderLen 211 = 216`). -/
theorem concreteValidCheckpoint_aligned :
    checkSerializedHeaderAligned concreteValidCheckpoint = true := by
  decide

/-- Concrete non-vacuity inhabitant for Pillar 1 (`HeaderFramingSafe`). -/
theorem p1_header_framing_inhabited :
    ∃ headerLen bufLen u j,
      checkHeaderFraming headerLen bufLen u j = true ∧
      HeaderFramingSafe headerLen bufLen u j :=
  ⟨216, 249, true, true, by decide,
   checkHeaderFraming_sound 216 249 true true (by decide)⟩

/-- Concrete non-vacuity inhabitant for Pillar 2 (`SpansPairwiseDisjoint` + `SpansExactCoverage`). -/
theorem p2_span_layout_inhabited :
    ∃ tensors dataLen,
      checkContiguousSpans tensors = some dataLen ∧
      SpansPairwiseDisjoint (tensors.map (fun t => t.span)) ∧
      SpansExactCoverage (tensors.map (fun t => t.span)) dataLen :=
  ⟨concreteValidCheckpoint.tensors, 25, by decide,
   checkContiguousSpans_disjoint_sound concreteValidCheckpoint.tensors 25 (by decide),
   checkContiguousSpans_exact_coverage_sound concreteValidCheckpoint.tensors 25 (by decide)⟩

/-- Concrete non-vacuity inhabitant for Pillar 3 (`DtypeShapeByteExact` on sub-byte `F4`). -/
theorem p3_f4_subbyte_inhabited :
    ∃ t : TensorDesc,
      t.dtype = .F4 ∧
      checkTensorDtypeShape t = true ∧
      DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) :=
  let t0 : TensorDesc :=
    { nameId := 2, dtype := .F4, shape := [1, 2], span := { start := 16, stop := 17 } }
  ⟨t0, rfl, by decide, checkTensorDtypeShape_sound t0 (by decide)⟩

/-- Concrete non-vacuity inhabitant for Pillar 4 (8-byte alignment + unique names). -/
theorem p4_alignment_and_names_inhabited :
    ∃ rawLen names,
      HeaderAlignmentSafe rawLen (alignHeaderLen rawLen) ∧
      checkUniqueNames names = true ∧
      UniqueNamesAndMetaSeparated names META_RESERVED_ID :=
  ⟨211, [1, 2, 3, 4], alignHeaderLen_safe 211, by decide,
   checkUniqueNames_sound [1, 2, 3, 4] (by decide)⟩

end SafetensorsCodeCert.Proofs.NonVacuity
