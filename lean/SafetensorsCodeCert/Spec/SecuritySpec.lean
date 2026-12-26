import Vendor.ConstellationCoreSingle
import SafetensorsCodeCert.Spec.Types

/-!
# Tier-1 Security Specifications for `huggingface/safetensors` (`v0.8.0`)

Human-auditable normative security invariants (Stratum 1, `<= 5.0%` project-owned TCB).
Zero calls to Tier-2 executable validators; every predicate is wired into `Proofs/`
and pinned in `Challenge.lean` and `VerifyAxioms.lean`.
-/

namespace SafetensorsCodeCert.Spec

/-- P1: Header framing length cap (`<= 100 MB`), non-overflowing `[8, 8 + N)` window,
and valid UTF-8 / JSON header bytes. -/
def HeaderFramingSafe (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool) : Prop :=
  HEADER_LEN_PREFIX ≤ bufLen ∧
  headerLen ≤ MAX_HEADER_SIZE ∧
  ConstellationCore.ByteSec.noOverflowWindow HEADER_LEN_PREFIX headerLen bufLen ∧
  utf8Valid = true ∧
  jsonValid = true

/-- P2a: Per-tensor byte span is monotone (`start <= stop`) and contained in `dataLen`. -/
def SpanBoundsAndMonotone (s : Span) (dataLen : Nat) : Prop :=
  s.start ≤ s.stop ∧ s.stop ≤ dataLen

/-- P2b: Two byte spans are non-overlapping via `ConstellationCore.MemLayout.spansDisjoint`. -/
def SpanPairDisjoint (a b : Span) : Prop :=
  ConstellationCore.MemLayout.spansDisjoint a.start (a.stop - a.start) b.start ∨
  ConstellationCore.MemLayout.spansDisjoint b.start (b.stop - b.start) a.start

/-- P2c: Every distinct pair of tensor spans in the list is non-overlapping. -/
def SpansPairwiseDisjoint : List Span → Prop
  | [] => True
  | s :: rest => (∀ t, t ∈ rest → SpanPairDisjoint s t) ∧ SpansPairwiseDisjoint rest

/-- P2d: Exact hole-free contiguous coverage of `dataLen` via `ConstellationCore.FinSum.listSum`
(zero internal gaps and zero trailing smuggled payload bytes). -/
def SpansExactCoverage (spans : List Span) (dataLen : Nat) : Prop :=
  ConstellationCore.FinSum.listSum (spans.map (fun s => Int.ofNat (s.stop - s.start))) =
    Int.ofNat dataLen

/-- P3: Overflow-free 64-bit `shapeProduct` and `nbits`, byte-aligned bit width,
and exact `nelements * bitsize = 8 * spanBytes` correspondence. -/
def DtypeShapeByteExact (d : Dtype) (shape : List Nat) (spanBytes : Nat) : Prop :=
  shapeProduct shape ≤ USIZE_MAX_64 ∧
  shapeProduct shape * dtypeBitsize d ≤ USIZE_MAX_64 ∧
  (shapeProduct shape * dtypeBitsize d) % 8 = 0 ∧
  shapeProduct shape * dtypeBitsize d = 8 * spanBytes

/-- P4a: 8-byte aligned serialized header window (`prepare()` `next_multiple_of(8)`). -/
def HeaderAlignmentSafe (rawLen paddedLen : Nat) : Prop :=
  rawLen ≤ paddedLen ∧
  paddedLen % HEADER_LEN_PREFIX = 0 ∧
  (HEADER_LEN_PREFIX + paddedLen) % HEADER_LEN_PREFIX = 0

/-- P4b: Zero-element (`0 ∈ shape`) and scalar (`shape = []`) tensor boundary safety. -/
def EmptyAndScalarSafe (d : Dtype) (shape : List Nat) (s : Span) (dataLen : Nat) : Prop :=
  SpanBoundsAndMonotone s dataLen ∧
  (0 ∈ shape → s.start = s.stop) ∧
  (shape = [] → dtypeBitsize d % 8 = 0 ∧ 8 * (s.stop - s.start) = dtypeBitsize d)

/-- P4c: Tensor name IDs are pairwise distinct and disjoint from reserved `"__metadata__"`. -/
def UniqueNamesAndMetaSeparated : List Nat → Nat → Prop
  | [], _ => True
  | n :: rest, metaId =>
    n ≠ metaId ∧ (∀ m, m ∈ rest → n ≠ m) ∧ UniqueNamesAndMetaSeparated rest metaId

/-- P5: End-to-end 4-pillar security contract for deserialized `safetensors` checkpoints. -/
def CheckpointValidSpec (hdr : CheckpointHeader) : Prop :=
  HeaderFramingSafe hdr.headerLen hdr.bufLen hdr.utf8Valid hdr.jsonValid ∧
  (∀ t, t ∈ hdr.tensors →
    SpanBoundsAndMonotone t.span (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen))) ∧
  SpansPairwiseDisjoint (hdr.tensors.map (fun t => t.span)) ∧
  SpansExactCoverage (hdr.tensors.map (fun t => t.span))
    (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen)) ∧
  (∀ t, t ∈ hdr.tensors →
    DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start)) ∧
  (∀ t, t ∈ hdr.tensors →
    EmptyAndScalarSafe t.dtype t.shape t.span
      (hdr.bufLen - (HEADER_LEN_PREFIX + hdr.headerLen))) ∧
  UniqueNamesAndMetaSeparated (hdr.tensors.map (fun t => t.nameId)) META_RESERVED_ID

end SafetensorsCodeCert.Spec
