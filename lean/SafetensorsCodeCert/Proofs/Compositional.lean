import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel
import SafetensorsCodeCert.Proofs.HeaderFraming
import SafetensorsCodeCert.Proofs.TensorSpanLayout
import SafetensorsCodeCert.Proofs.DtypeShapeOverflow
import SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors
import SafetensorsCodeCert.Proofs.NonVacuity

/-!
# Pillar 5: End-to-End Compositional Crown (`SafeTensors::deserialize` & `tensor`)

Composes Pillars 1–4 into the genuine 4-pillar conjunction crown
`safetensors_header_valid_crown`, proves safe full-buffer tensor lookup
(`safetensors_tensor_lookup_safe`), and certifies non-vacuity via
`safetensors_crown_inhabited`. Strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
-/

namespace SafetensorsCodeCert.Proofs.Compositional

open ConstellationCore
open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.HeaderFraming
open SafetensorsCodeCert.Proofs.TensorSpanLayout
open SafetensorsCodeCert.Proofs.DtypeShapeOverflow
open SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors
open SafetensorsCodeCert.Proofs.NonVacuity

/-- P5 Master 4-Pillar Conjunction Crown:
Every checkpoint accepted by `validateCheckpoint` simultaneously satisfies:
1. `P1`: `HeaderFramingSafe` (`<= 100 MB`, overflow-free `[8, 8+N)` window, valid UTF-8/JSON),
2. `P2`: Per-tensor `SpanBoundsAndMonotone`, `SpansPairwiseDisjoint` (`MemLayout.spansDisjoint`),
   and exact hole-free `SpansExactCoverage` (`FinSum.listSum`, zero gaps / zero trailing smuggling),
3. `P3`: Per-tensor `DtypeShapeByteExact` (64-bit overflow-free `shapeProduct` & `nbits`, byte-aligned,
   exact `nelements * bitsize = 8 * (stop - start)`),
4. `P4`: Per-tensor `EmptyAndScalarSafe`, `UniqueNamesAndMetaSeparated` (`__metadata__` isolated),
   plus `HeaderAlignmentSafe hdr.rawHeaderLen (alignHeaderLen hdr.rawHeaderLen)` for serialized headers. -/
theorem safetensors_header_valid_crown (hdr : CheckpointHeader)
    (h : validateCheckpoint hdr = true) :
    CheckpointValidSpec hdr ∧
    HeaderAlignmentSafe hdr.rawHeaderLen (alignHeaderLen hdr.rawHeaderLen) := by
  unfold validateCheckpoint at h
  cases hpre : (checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid &&
                checkUniqueNames (hdr.tensors.map (fun t => t.nameId))) with
  | false =>
    rw [hpre] at h
    exact Bool.noConfusion h
  | true =>
    rw [hpre] at h
    have hFrameBool : checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid = true :=
      bool_and_left hpre
    have hNamesBool : checkUniqueNames (hdr.tensors.map (fun t => t.nameId)) = true :=
      bool_and_right hpre
    cases hspans : checkContiguousSpans hdr.tensors with
    | none =>
      rw [hspans] at h
      exact Bool.noConfusion h
    | some bufferEnd =>
      rw [hspans] at h
      have hBufEq : bufferEnd + HEADER_LEN_PREFIX + hdr.headerLen = hdr.bufLen :=
        of_decide_eq_true h
      have hEndEq : bufferEnd = hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen) :=
        (exact_buffer_end_zero_trailing bufferEnd hdr.headerLen hdr.bufLen hBufEq).1
      have hP1 : HeaderFramingSafe hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid :=
        checkHeaderFraming_sound hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid hFrameBool
      have hSpansData : checkContiguousSpans hdr.tensors =
          some (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) := by
        rw [← hEndEq]
        exact hspans
      have hP2Bounds : ∀ t, t ∈ hdr.tensors →
          SpanBoundsAndMonotone t.span (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) :=
        checkContiguousSpans_bounds_sound hdr.tensors _ hSpansData
      have hP2Disjoint : SpansPairwiseDisjoint (hdr.tensors.map (fun t => t.span)) :=
        checkContiguousSpans_disjoint_sound hdr.tensors _ hSpansData
      have hP2Cov : SpansExactCoverage (hdr.tensors.map (fun t => t.span))
          (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) :=
        checkContiguousSpans_exact_coverage_sound hdr.tensors _ hSpansData
      have hP3 : ∀ t, t ∈ hdr.tensors →
          DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) := by
        intro t ht
        have hm := checkContiguousSpansAux_member_bounds hdr.tensors 0
          (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) hSpansData t ht
        exact checkTensorDtypeShape_sound t hm.2.2.2
      have hP4EmptyScalar : ∀ t, t ∈ hdr.tensors →
          EmptyAndScalarSafe t.dtype t.shape t.span
            (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) := by
        intro t ht
        exact empty_and_scalar_safe_of_bounds_and_dtype t _ (hP2Bounds t ht) (hP3 t ht)
      have hP4Names : UniqueNamesAndMetaSeparated
          (hdr.tensors.map (fun t => t.nameId)) META_RESERVED_ID :=
        checkUniqueNames_sound (hdr.tensors.map (fun t => t.nameId)) hNamesBool
      exact ⟨⟨hP1, hP2Bounds, hP2Disjoint, hP2Cov, hP3, hP4EmptyScalar, hP4Names⟩,
             alignHeaderLen_safe hdr.rawHeaderLen⟩

/-- P5 End-to-End Tensor Lookup Safety (`SafeTensors::tensor(name)`):
every tensor in a certified checkpoint resolves to an in-bounds, overflow-free slice
inside the full file buffer `[8 + headerLen, bufLen]` with exact byte size. -/
theorem safetensors_tensor_lookup_safe (hdr : CheckpointHeader)
    (h : validateCheckpoint hdr = true) (t : TensorDesc) (ht : t ∈ hdr.tensors) :
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + hdr.headerLen + t.span.start)
      (t.span.stop - t.span.start) hdr.bufLen = true ∧
    DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) := by
  have hcrown := (safetensors_header_valid_crown hdr h).1
  have hFrameBool : checkHeaderFraming hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid = true :=
    checkHeaderFraming_complete hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid hcrown.1
  have hBounds := hcrown.2.1 t ht
  have hSlice := tensor_slice_in_full_buffer hdr.headerLen hdr.bufLen
    t.span.start t.span.stop hdr.utf8Valid hdr.jsonValid hFrameBool hBounds.1 hBounds.2
  exact ⟨hSlice, hcrown.2.2.2.2.1 t ht⟩

/-- P5 Concrete Non-Vacuity Crown Inhabitant (`ESC-05`):
proves the premises of `safetensors_header_valid_crown` are concretely inhabited by
`concreteValidCheckpoint` (`F32` + `F4` + scalar `I64` + empty `U8`). -/
theorem safetensors_crown_inhabited :
    ∃ hdr : CheckpointHeader,
      validateCheckpoint hdr = true ∧
      CheckpointValidSpec hdr ∧
      HeaderAlignmentSafe hdr.rawHeaderLen (alignHeaderLen hdr.rawHeaderLen) :=
  let hc := safetensors_header_valid_crown concreteValidCheckpoint concreteValidCheckpoint_validates
  ⟨concreteValidCheckpoint, concreteValidCheckpoint_validates, hc.1, hc.2⟩

end SafetensorsCodeCert.Proofs.Compositional
