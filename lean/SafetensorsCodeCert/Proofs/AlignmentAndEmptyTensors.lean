import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel
import SafetensorsCodeCert.Proofs.DtypeShapeOverflow

/-!
# Pillar 4: Header Alignment, Zero-Element & Scalar Tensors, Unique Name Table

Proves 8-byte header alignment padding (`alignHeaderLen` via `MemLayout.alignPad_ge_and_aligned`),
zero-element tensor safety (`0 ∈ shape → start = stop`), scalar tensor safety (`shape = []`),
and unique tensor-name / `"__metadata__"` key separation via `CertComb.checkAll_iff` and
`CertComb.checkAllDistinctPairs_sound`. Strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
-/

namespace SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors

open ConstellationCore
open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.DtypeShapeOverflow

/-- Helper: any shape containing `0` has exact `shapeProduct = 0`. -/
theorem shapeProduct_zero_of_mem_zero (shape : List Nat) (hz : 0 ∈ shape) :
    shapeProduct shape = 0 := by
  induction shape with
  | nil => cases hz
  | cons d ds ih =>
    cases hz with
    | head =>
      show 0 * shapeProduct ds = 0
      exact Nat.zero_mul (shapeProduct ds)
    | tail _ hmem =>
      show d * shapeProduct ds = 0
      rw [ih hmem, Nat.mul_zero]

/-- Helper: scalar `shape = []` has exact `shapeProduct = 1`. -/
theorem shapeProduct_scalar : shapeProduct [] = 1 := rfl

/-- P4a Header 8-Byte Alignment Soundness via `MemLayout.alignPad_ge_and_aligned`:
`alignHeaderLen rawLen` pads `rawLen` to an 8-byte boundary so `8 + paddedLen` is also 8-byte aligned. -/
theorem alignHeaderLen_safe (rawLen : Nat) :
    HeaderAlignmentSafe rawLen (alignHeaderLen rawLen) := by
  have hpos : 0 < HEADER_LEN_PREFIX := by decide
  have hp := MemLayout.alignPad_ge_and_aligned rawLen HEADER_LEN_PREFIX hpos
  have hmod2 : (HEADER_LEN_PREFIX + alignHeaderLen rawLen) % HEADER_LEN_PREFIX = 0 := by
    have h1 : HEADER_LEN_PREFIX + alignHeaderLen rawLen =
        alignHeaderLen rawLen + 1 * HEADER_LEN_PREFIX := by
      rw [Nat.one_mul, Nat.add_comm]
    rw [h1, Nat.add_mul_mod_self_right]
    exact hp.2
  exact ⟨hp.1, hp.2, hmod2⟩

/-- P4b Adjacent Aligned Span Disjointness via `MemLayout.adjacent_aligned_spans_disjoint`. -/
theorem aligned_header_data_disjoint (rawLen : Nat) :
    MemLayout.spansDisjoint HEADER_LEN_PREFIX rawLen
      (HEADER_LEN_PREFIX + alignHeaderLen rawLen) :=
  MemLayout.adjacent_aligned_spans_disjoint HEADER_LEN_PREFIX rawLen HEADER_LEN_PREFIX (by decide)

/-- P4c Zero-Element & Scalar Tensor Safety from `SpanBoundsAndMonotone` + `DtypeShapeByteExact`. -/
theorem empty_and_scalar_safe_of_bounds_and_dtype (t : TensorDesc) (dataLen : Nat)
    (hb : SpanBoundsAndMonotone t.span dataLen)
    (hd : DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start)) :
    EmptyAndScalarSafe t.dtype t.shape t.span dataLen := by
  refine ⟨hb, ?_, ?_⟩
  · intro hz
    have hzero : shapeProduct t.shape = 0 := shapeProduct_zero_of_mem_zero t.shape hz
    have h8 : 8 * (t.span.stop - t.span.start) = 0 := by
      have hEq := hd.2.2.2
      rw [hzero, Nat.zero_mul] at hEq
      exact hEq.symm
    have hdiff : t.span.stop - t.span.start = 0 := by
      cases hsub : t.span.stop - t.span.start with
      | zero => rfl
      | succ k =>
        rw [hsub] at h8
        exact Nat.noConfusion h8
    have hge : t.span.stop ≤ t.span.start := Nat.le_of_sub_eq_zero hdiff
    exact Nat.le_antisymm hb.1 hge
  · intro hnil
    rw [hnil] at hd
    unfold DtypeShapeByteExact at hd
    have h1 : shapeProduct [] * dtypeBitsize t.dtype = dtypeBitsize t.dtype := Nat.one_mul _
    rw [h1] at hd
    exact ⟨hd.2.2.1, hd.2.2.2.symm⟩

/-- P4d Sub-Byte Scalar Rejection: 4-bit `F4` and 6-bit `F6` scalar tensors (`shape = []`)
cannot be byte-aligned and are always rejected by `checkTensorDtypeShape`. -/
theorem reject_subbyte_scalar_f4 (nameId : Nat) (s : Span) :
    checkTensorDtypeShape { nameId := nameId, dtype := .F4, shape := [], span := s } = false := by
  unfold checkTensorDtypeShape checkCheckedShapeProduct checkCheckedShapeProductAux
  rfl

/-- P4e Unique Name Table & `"__metadata__"` Separation Soundness via
`CertComb.checkAll_iff` and `CertComb.checkAllDistinctPairs_sound`. -/
theorem checkUniqueNames_sound (names : List Nat) :
    checkUniqueNames names = true →
    UniqueNamesAndMetaSeparated names META_RESERVED_ID := by
  induction names with
  | nil =>
    intro _
    exact True.intro
  | cons a tl ih =>
    intro h
    unfold checkUniqueNames at h
    have hNoMeta : checkAll (fun n => decide (n ≠ META_RESERVED_ID)) (a :: tl) = true :=
      bool_and_left h
    have hDistinct : checkAllDistinctPairs (fun x y => decide (x ≠ y)) (a :: tl) = true :=
      bool_and_right h
    have hMetaAll : ∀ x, x ∈ (a :: tl) → decide (x ≠ META_RESERVED_ID) = true :=
      (checkAll_iff (fun n => decide (n ≠ META_RESERVED_ID)) (a :: tl)).mp hNoMeta
    have hANeMeta : a ≠ META_RESERVED_ID :=
      of_decide_eq_true (hMetaAll a (List.Mem.head tl))
    have hSplit := checkAllDistinctPairs_sound (fun x y => decide (x ≠ y)) (a :: tl) hDistinct a tl rfl
    have hANeTl : ∀ m, m ∈ tl → a ≠ m := fun m hm => of_decide_eq_true (hSplit.1 m hm)
    have hTlMeta : checkAll (fun n => decide (n ≠ META_RESERVED_ID)) tl = true :=
      (checkAll_iff (fun n => decide (n ≠ META_RESERVED_ID)) tl).mpr
        (fun x hx => hMetaAll x (List.Mem.tail a hx))
    have hTl : checkUniqueNames tl = true := by
      unfold checkUniqueNames
      rw [hTlMeta, hSplit.2]
      rfl
    exact ⟨hANeMeta, hANeTl, ih hTl⟩

/-- P4f Duplicate Name Rejection: any list with two equal adjacent tensor name IDs is rejected. -/
theorem reject_duplicate_adjacent_name (a : Nat) (rest : List Nat) :
    checkUniqueNames (a :: a :: rest) = false := by
  unfold checkUniqueNames checkAllDistinctPairs checkAll
  have heq : decide (a ≠ a) = false := decide_eq_false (fun h => h rfl)
  rw [heq]
  cases checkAll (fun n => decide (n ≠ META_RESERVED_ID)) (a :: rest) <;>
  cases decide (a ≠ META_RESERVED_ID) <;> rfl

/-- P4g Reserved `"__metadata__"` Name Rejection: `META_RESERVED_ID` in tensor table is rejected. -/
theorem reject_metadata_key_in_tensors (rest : List Nat) :
    checkUniqueNames (META_RESERVED_ID :: rest) = false := by
  unfold checkUniqueNames checkAll
  rfl

end SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors
