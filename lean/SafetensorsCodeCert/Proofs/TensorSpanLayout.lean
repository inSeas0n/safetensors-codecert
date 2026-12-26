import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.SecuritySpec
import SafetensorsCodeCert.Spec.HeaderModel

/-!
# Pillar 2: Tensor Span Layout, Pairwise Disjointness & Exact Coverage (`Metadata::validate`)

Proves per-tensor monotonicity and containment (`start <= stop <= dataLen`),
pairwise disjointness via `ConstellationCore.MemLayout.spansDisjoint` and
`ConstellationCore.CertComb.checkAllDistinctPairs_sound`, and exact hole-free
coverage via `ConstellationCore.FinSum.listSum` (zero gaps and zero trailing
smuggled payload bytes). Strictly `<= {propext}` (`0 Classical.choice`, `0 Quot.sound`).
-/

namespace SafetensorsCodeCert.Proofs.TensorSpanLayout

open ConstellationCore
open ConstellationCore.CertComb
open SafetensorsCodeCert.Spec

/-- Constructive `List.map` membership elimination (`0 Quot.sound`, `0 Classical.choice`). -/
private theorem mem_map_elim {α β : Type} (f : α → β) :
    ∀ (xs : List α) (y : β), y ∈ xs.map f → ∃ x, x ∈ xs ∧ f x = y
  | [], _, h => nomatch h
  | a :: tl, y, h => by
    cases h with
    | head => exact ⟨a, List.Mem.head tl, rfl⟩
    | tail _ hmem =>
      rcases mem_map_elim f tl y hmem with ⟨x, hx, heq⟩
      exact ⟨x, List.Mem.tail a hx, heq⟩

/-- Constructive `Nat` telescoping identity `(b - a) + (c - b) = c - a` for `a <= b <= c`. -/
private theorem nat_sub_add_sub {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    (b - a) + (c - b) = c - a := by
  have hac : a ≤ c := Nat.le_trans hab hbc
  apply Nat.add_right_cancel (m := a)
  calc
    ((b - a) + (c - b)) + a = (c - b) + ((b - a) + a) := by
      rw [Nat.add_comm (b - a) (c - b), Nat.add_assoc]
    _ = (c - b) + b := by rw [Nat.sub_add_cancel hab]
    _ = c := Nat.sub_add_cancel hbc
    _ = (c - a) + a := (Nat.sub_add_cancel hac).symm

/-- Helper: monotonic cursor progress in `checkContiguousSpansAux`. -/
theorem checkContiguousSpansAux_cursor_le (tensors : List TensorDesc) :
    ∀ cur finalEnd,
      checkContiguousSpansAux cur tensors = some finalEnd →
      cur ≤ finalEnd := by
  induction tensors with
  | nil =>
    intro cur finalEnd h
    injection h with heq
    rw [heq]
    exact Nat.le_refl finalEnd
  | cons t rest ih =>
    intro cur finalEnd h
    cases hcond : (decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) &&
                   checkTensorDtypeShape t) with
    | false =>
      change (if (decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) &&
                  checkTensorDtypeShape t)
              then checkContiguousSpansAux t.span.stop rest else none) = some finalEnd at h
      rw [hcond] at h
      change none = some finalEnd at h
      cases h
    | true =>
      change (if (decide (t.span.start = cur) && decide (t.span.start ≤ t.span.stop) &&
                  checkTensorDtypeShape t)
              then checkContiguousSpansAux t.span.stop rest else none) = some finalEnd at h
      rw [hcond] at h
      have h12 := bool_and_left hcond
      have hEq : t.span.start = cur := of_decide_eq_true (bool_and_left h12)
      have hLe : t.span.start ≤ t.span.stop := of_decide_eq_true (bool_and_right h12)
      have hRest : t.span.stop ≤ finalEnd := ih t.span.stop finalEnd h
      rw [← hEq]
      exact Nat.le_trans hLe hRest

/-- Helper: every tensor validated from `cur` lies within `[cur, finalEnd]` with `start <= stop`
and passes `checkTensorDtypeShape`. -/
theorem checkContiguousSpansAux_member_bounds (tensors : List TensorDesc) :
    ∀ cur finalEnd,
      checkContiguousSpansAux cur tensors = some finalEnd →
      ∀ t, t ∈ tensors →
        cur ≤ t.span.start ∧ t.span.start ≤ t.span.stop ∧
        t.span.stop ≤ finalEnd ∧ checkTensorDtypeShape t = true := by
  induction tensors with
  | nil =>
    intro cur finalEnd _ t ht
    cases ht
  | cons hd tl ih =>
    intro cur finalEnd h t ht
    cases hcond : (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                   checkTensorDtypeShape hd) with
    | false =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      change none = some finalEnd at h
      cases h
    | true =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      have h12 := bool_and_left hcond
      have hDtype : checkTensorDtypeShape hd = true := bool_and_right hcond
      have hEq : hd.span.start = cur := of_decide_eq_true (bool_and_left h12)
      have hLe : hd.span.start ≤ hd.span.stop := of_decide_eq_true (bool_and_right h12)
      have hStopLe : hd.span.stop ≤ finalEnd := checkContiguousSpansAux_cursor_le tl hd.span.stop finalEnd h
      cases ht with
      | head =>
        exact ⟨by rw [hEq]; exact Nat.le_refl cur, hLe, hStopLe, hDtype⟩
      | tail _ hmem =>
        have hrec := ih hd.span.stop finalEnd h t hmem
        have hCurLeStop : cur ≤ hd.span.stop := by rw [← hEq]; exact hLe
        exact ⟨Nat.le_trans hCurLeStop hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2⟩

/-- Helper: contiguous validation guarantees `SpansPairwiseDisjoint` via `MemLayout.spansDisjoint`. -/
theorem checkContiguousSpansAux_disjoint (tensors : List TensorDesc) :
    ∀ cur finalEnd,
      checkContiguousSpansAux cur tensors = some finalEnd →
      SpansPairwiseDisjoint (tensors.map (fun t => t.span)) := by
  induction tensors with
  | nil =>
    intro cur finalEnd _
    exact True.intro
  | cons hd tl ih =>
    intro cur finalEnd h
    cases hcond : (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                   checkTensorDtypeShape hd) with
    | false =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      change none = some finalEnd at h
      cases h
    | true =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      have h12 := bool_and_left hcond
      have hLe : hd.span.start ≤ hd.span.stop := of_decide_eq_true (bool_and_right h12)
      constructor
      · intro s hs
        have hMem : ∃ u, u ∈ tl ∧ u.span = s := mem_map_elim (fun t => t.span) tl s hs
        rcases hMem with ⟨u, huMem, huEq⟩
        have huB := checkContiguousSpansAux_member_bounds tl hd.span.stop finalEnd h u huMem
        rw [← huEq]
        apply Or.inl
        unfold MemLayout.spansDisjoint
        rw [Nat.add_sub_of_le hLe]
        exact huB.1
      · exact ih hd.span.stop finalEnd h

/-- Helper: telescoping `FinSum.listSum` exact coverage identity from cursor `cur` to `finalEnd`. -/
theorem checkContiguousSpansAux_exact_sum (tensors : List TensorDesc) :
    ∀ cur finalEnd,
      checkContiguousSpansAux cur tensors = some finalEnd →
      FinSum.listSum ((tensors.map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) =
        Int.ofNat (finalEnd - cur) := by
  induction tensors with
  | nil =>
    intro cur finalEnd h
    injection h with heq
    rw [heq, Nat.sub_self]
    exact FinSum.listSum_nil
  | cons hd tl ih =>
    intro cur finalEnd h
    cases hcond : (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                   checkTensorDtypeShape hd) with
    | false =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      change none = some finalEnd at h
      cases h
    | true =>
      change (if (decide (hd.span.start = cur) && decide (hd.span.start ≤ hd.span.stop) &&
                  checkTensorDtypeShape hd)
              then checkContiguousSpansAux hd.span.stop tl else none) = some finalEnd at h
      rw [hcond] at h
      have h12 := bool_and_left hcond
      have hEq : hd.span.start = cur := of_decide_eq_true (bool_and_left h12)
      have hLe : hd.span.start ≤ hd.span.stop := of_decide_eq_true (bool_and_right h12)
      have hStopLe : hd.span.stop ≤ finalEnd :=
        checkContiguousSpansAux_cursor_le tl hd.span.stop finalEnd h
      have hTail := ih hd.span.stop finalEnd h
      have hCons : FinSum.listSum
          (((hd :: tl).map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) =
          Int.ofNat (hd.span.stop - hd.span.start) +
          FinSum.listSum ((tl.map (fun t => t.span)).map (fun s => Int.ofNat (s.stop - s.start))) :=
        FinSum.listSum_cons _ _
      rw [hCons, hTail, hEq]
      have hCurLeStop : cur ≤ hd.span.stop := by rw [← hEq]; exact hLe
      have hNat := nat_sub_add_sub hCurLeStop hStopLe
      have hInt : Int.ofNat (hd.span.stop - cur) + Int.ofNat (finalEnd - hd.span.stop) =
          Int.ofNat ((hd.span.stop - cur) + (finalEnd - hd.span.stop)) := rfl
      rw [hInt, hNat]

/-- P2a Soundness: every tensor span validated by `checkContiguousSpans` is monotone and in-bounds. -/
theorem checkContiguousSpans_bounds_sound (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    ∀ t, t ∈ tensors → SpanBoundsAndMonotone t.span dataLen := by
  intro t ht
  have hb := checkContiguousSpansAux_member_bounds tensors 0 dataLen h t ht
  exact ⟨hb.2.1, hb.2.2.1⟩

/-- P2b Soundness: `checkContiguousSpans` guarantees pairwise disjointness of all tensor spans. -/
theorem checkContiguousSpans_disjoint_sound (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    SpansPairwiseDisjoint (tensors.map (fun t => t.span)) :=
  checkContiguousSpansAux_disjoint tensors 0 dataLen h

/-- P2c Soundness: `checkContiguousSpans` guarantees exact hole-free contiguous coverage
via `ConstellationCore.FinSum.listSum` (zero gaps, zero trailing bytes). -/
theorem checkContiguousSpans_exact_coverage_sound (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    SpansExactCoverage (tensors.map (fun t => t.span)) dataLen := by
  unfold SpansExactCoverage
  have hs := checkContiguousSpansAux_exact_sum tensors 0 dataLen h
  rw [Nat.sub_zero] at hs
  exact hs

/-- P2d CertComb Bridge: explicit boolean distinct-pair disjointness checker certifies `SpansPairwiseDisjoint`. -/
def checkSpansDisjointBool (spans : List Span) : Bool :=
  checkAllDistinctPairs
    (fun a b => decide (a.start + (a.stop - a.start) ≤ b.start) ||
                decide (b.start + (b.stop - b.start) ≤ a.start))
    spans

theorem checkSpansDisjointBool_sound (spans : List Span)
    (h : checkSpansDisjointBool spans = true) :
    SpansPairwiseDisjoint spans := by
  induction spans with
  | nil => exact True.intro
  | cons a tl ih =>
    have hsplit := checkAllDistinctPairs_sound
      (fun (x y : Span) => decide (x.start + (x.stop - x.start) ≤ y.start) ||
                  decide (y.start + (y.stop - y.start) ≤ x.start))
      (a :: tl) h a tl rfl
    constructor
    · intro b hb
      have hpair := hsplit.1 b hb
      unfold SpanPairDisjoint MemLayout.spansDisjoint
      cases bool_or_cases hpair with
      | inl hl => exact Or.inl (of_decide_eq_true hl)
      | inr hr => exact Or.inr (of_decide_eq_true hr)
    · exact ih hsplit.2

/-- P2e FinSum Non-Negativity & Concatenation Conservation: splitting a span list preserves
total covered byte mass via `ConstellationCore.FinSum.listSum_append` and `listSum_nonneg`. -/
theorem spans_coverage_append_nonneg (xs ys : List Span) :
    (0 : Int) ≤ FinSum.listSum (xs.map (fun s => Int.ofNat (s.stop - s.start))) ∧
    FinSum.listSum ((xs ++ ys).map (fun s => Int.ofNat (s.stop - s.start))) =
      FinSum.listSum (xs.map (fun s => Int.ofNat (s.stop - s.start))) +
      FinSum.listSum (ys.map (fun s => Int.ofNat (s.stop - s.start))) := by
  constructor
  · apply FinSum.listSum_nonneg
    intro z hz
    rcases mem_map_elim (fun s => Int.ofNat (s.stop - s.start)) xs z hz with ⟨s, _, rfl⟩
    exact Int.natCast_nonneg (s.stop - s.start)
  · rw [List.map_append]
    exact FinSum.listSum_append _ _

/-- P2f Zero Trailing Smuggled Payload Bytes: exact file length match leaves `0` unreferenced bytes. -/
theorem exact_buffer_end_zero_trailing (bufferEnd headerLen bufLen : Nat)
    (h : bufferEnd + HEADER_LEN_PREFIX + headerLen = bufLen) :
    bufferEnd = bufLen - (HEADER_LEN_PREFIX + headerLen) ∧
    bufLen - (HEADER_LEN_PREFIX + headerLen) - bufferEnd = 0 := by
  have h1 : bufferEnd + (HEADER_LEN_PREFIX + headerLen) = bufLen := by
    rw [← Nat.add_assoc]
    exact h
  have heq : bufferEnd = bufLen - (HEADER_LEN_PREFIX + headerLen) := by
    rw [← h1, Nat.add_sub_cancel]
  exact ⟨heq, by rw [← heq, Nat.sub_self]⟩

end SafetensorsCodeCert.Proofs.TensorSpanLayout
