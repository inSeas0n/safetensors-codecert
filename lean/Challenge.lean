import SafetensorsCodeCert

/-!
# Palomar Verification Challenge (`Challenge.lean`)

Minimal-import challenge file restating 30 certified headline examples across
Pillars 1–5, structural non-vacuity, 144-vector golden parity, and all 5
`BugInjection` mutants (`M01`–`M05`), with exact `#guard_msgs` axiom pins
(`<= {propext}`, `0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`).
-/

open ConstellationCore
open SafetensorsCodeCert.Spec
open SafetensorsCodeCert.Proofs.HeaderFraming
open SafetensorsCodeCert.Proofs.TensorSpanLayout
open SafetensorsCodeCert.Proofs.DtypeShapeOverflow
open SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors
open SafetensorsCodeCert.Proofs.NonVacuity
open SafetensorsCodeCert.Proofs.Compositional
open SafetensorsCodeCert.BugInjection

/-! ### Pillar 1: Header Framing & Exact Buffer Partition -/

example (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true) :
    HeaderFramingSafe headerLen bufLen utf8Valid jsonValid :=
  checkHeaderFraming_sound headerLen bufLen utf8Valid jsonValid h

example (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true ↔
      HeaderFramingSafe headerLen bufLen utf8Valid jsonValid :=
  checkHeaderFraming_iff headerLen bufLen utf8Valid jsonValid

example (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true) :
    ByteSec.sliceInBounds 0 (HEADER_LEN_PREFIX + headerLen) bufLen = true ∧
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + headerLen)
      (bufLen - (HEADER_LEN_PREFIX + headerLen)) bufLen = true ∧
    (HEADER_LEN_PREFIX + headerLen) + (bufLen - (HEADER_LEN_PREFIX + headerLen)) = bufLen :=
  header_data_partition_safe headerLen bufLen utf8Valid jsonValid h

example (headerLen bufLen s e : Nat) (utf8Valid jsonValid : Bool)
    (h : checkHeaderFraming headerLen bufLen utf8Valid jsonValid = true)
    (hle : s ≤ e) (hbound : e ≤ bufLen - (HEADER_LEN_PREFIX + headerLen)) :
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + headerLen + s) (e - s) bufLen = true :=
  tensor_slice_in_full_buffer headerLen bufLen s e utf8Valid jsonValid h hle hbound

example (headerLen bufLen : Nat) (utf8Valid jsonValid : Bool)
    (hgt : MAX_HEADER_SIZE < headerLen) :
    checkHeaderFraming headerLen bufLen utf8Valid jsonValid = false :=
  reject_header_too_large headerLen bufLen utf8Valid jsonValid hgt

/-! ### Pillar 2: Tensor Span Layout, Pairwise Disjointness & Exact Coverage -/

example (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    ∀ t, t ∈ tensors → SpanBoundsAndMonotone t.span dataLen :=
  checkContiguousSpans_bounds_sound tensors dataLen h

example (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    SpansPairwiseDisjoint (tensors.map (fun t => t.span)) :=
  checkContiguousSpans_disjoint_sound tensors dataLen h

example (tensors : List TensorDesc) (dataLen : Nat)
    (h : checkContiguousSpans tensors = some dataLen) :
    SpansExactCoverage (tensors.map (fun t => t.span)) dataLen :=
  checkContiguousSpans_exact_coverage_sound tensors dataLen h

example (spans : List Span) (h : checkSpansDisjointBool spans = true) :
    SpansPairwiseDisjoint spans :=
  checkSpansDisjointBool_sound spans h

example (bufferEnd headerLen bufLen : Nat)
    (h : bufferEnd + HEADER_LEN_PREFIX + headerLen = bufLen) :
    bufferEnd = bufLen - (HEADER_LEN_PREFIX + headerLen) ∧
    bufLen - (HEADER_LEN_PREFIX + headerLen) - bufferEnd = 0 :=
  exact_buffer_end_zero_trailing bufferEnd headerLen bufLen h

/-! ### Pillar 3: Dtype, Shape `checked_mul` Overflow Immunity & Sub-Byte Divisibility -/

example (a b p : Nat) (h : checkedMul64 a b = some p) :
    p = a * b ∧ a * b ≤ USIZE_MAX_64 :=
  checkedMul64_sound a b p h

example (shape : List Nat) (p : Nat) (h : checkCheckedShapeProduct shape = some p) :
    p = shapeProduct shape ∧ shapeProduct shape ≤ USIZE_MAX_64 :=
  checkCheckedShapeProduct_sound shape p h

example (t : TensorDesc) (h : checkTensorDtypeShape t = true) :
    DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) :=
  checkTensorDtypeShape_sound t h

example (n : Nat) : (n * dtypeBitsize .F4) % 8 = 0 ↔ n % 2 = 0 :=
  f4_divisibility_iff n

example (n : Nat) : (n * dtypeBitsize .F6_E2M3) % 8 = 0 ↔ n % 4 = 0 :=
  f6_e2m3_divisibility_iff n

example :
    checkCheckedShapeProduct [4294967296, 4294967296] = none ∧
    wrappingMul64 4294967296 4294967296 = 0 :=
  reject_u64_wraparound_shape

/-! ### Pillar 4: Header Alignment, Empty/Scalar Tensors & Unique Names -/

example (rawLen : Nat) : HeaderAlignmentSafe rawLen (alignHeaderLen rawLen) :=
  alignHeaderLen_safe rawLen

example (t : TensorDesc) (dataLen : Nat)
    (hb : SpanBoundsAndMonotone t.span dataLen)
    (hd : DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start)) :
    EmptyAndScalarSafe t.dtype t.shape t.span dataLen :=
  empty_and_scalar_safe_of_bounds_and_dtype t dataLen hb hd

example (names : List Nat) (h : checkUniqueNames names = true) :
    UniqueNamesAndMetaSeparated names META_RESERVED_ID :=
  checkUniqueNames_sound names h

/-! ### Pillar 5: Compositional Crown, Non-Vacuity & 144-Vector Golden Parity -/

example (hdr : CheckpointHeader) (h : validateCheckpoint hdr = true) :
    CheckpointValidSpec hdr ∧
    HeaderAlignmentSafe hdr.rawHeaderLen (alignHeaderLen hdr.rawHeaderLen) :=
  safetensors_header_valid_crown hdr h

example (hdr : CheckpointHeader) (h : validateCheckpoint hdr = true)
    (t : TensorDesc) (ht : t ∈ hdr.tensors) :
    ByteSec.sliceInBounds (HEADER_LEN_PREFIX + hdr.headerLen + t.span.start)
      (t.span.stop - t.span.start) hdr.bufLen = true ∧
    DtypeShapeByteExact t.dtype t.shape (t.span.stop - t.span.start) :=
  safetensors_tensor_lookup_safe hdr h t ht

example :
    ∃ hdr : CheckpointHeader,
      validateCheckpoint hdr = true ∧
      CheckpointValidSpec hdr ∧
      HeaderAlignmentSafe hdr.rawHeaderLen (alignHeaderLen hdr.rawHeaderLen) :=
  safetensors_crown_inhabited

example : allGoldenVectors.length = 144 :=
  allGoldenVectors_length

example : BugCert.allParityMatch (allGoldenVectors.map toParityRow) = true :=
  allGoldenVectors_parity_certified

/-! ### BugInjection Mutants (`M01`–`M05`) Disproofs -/

example : ¬ (∀ hdr : CheckpointHeader, Mutants.M01.m01BuggySafe hdr = true) :=
  Mutants.M01.buggy_not_safe

example : ¬ (∀ hdr : CheckpointHeader, Mutants.M02.m02BuggySafe hdr = true) :=
  Mutants.M02.buggy_not_safe

example : ¬ (∀ hdr : CheckpointHeader, Mutants.M03.m03BuggySafe hdr = true) :=
  Mutants.M03.buggy_not_safe

example : ¬ (∀ hdr : CheckpointHeader, Mutants.M04.m04BuggySafe hdr = true) :=
  Mutants.M04.buggy_not_safe

example : ¬ (∀ ts : List TensorDesc, Mutants.M05.m05BuggySafe ts = true) :=
  Mutants.M05.buggy_not_safe

example :
    (¬ ∀ hdr, Mutants.M01.m01BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M02.m02BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M03.m03BuggySafe hdr = true) ∧
    (¬ ∀ hdr, Mutants.M04.m04BuggySafe hdr = true) ∧
    (¬ ∀ ts,  Mutants.M05.m05BuggySafe ts = true) ∧
    Mutants.M01.m01CleanSafe ≠ Mutants.M01.m01BuggySafe ∧
    Mutants.M02.m02CleanSafe ≠ Mutants.M02.m02BuggySafe ∧
    Mutants.M03.m03CleanSafe ≠ Mutants.M03.m03BuggySafe ∧
    Mutants.M04.m04CleanSafe ≠ Mutants.M04.m04BuggySafe ∧
    Mutants.M05.m05CleanSafe ≠ Mutants.M05.m05BuggySafe :=
  all_five_mutants_disproved

/-! ### Exact Palomar Axiom Pins (`<= {propext}`) -/

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_sound

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_iff

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.header_data_partition_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.header_data_partition_safe

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.tensor_slice_in_full_buffer' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.tensor_slice_in_full_buffer

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.reject_header_too_large' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.reject_header_too_large

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_bounds_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_bounds_sound

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_disjoint_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_disjoint_sound

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_exact_coverage_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_exact_coverage_sound

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkSpansDisjointBool_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkSpansDisjointBool_sound

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.exact_buffer_end_zero_trailing' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.exact_buffer_end_zero_trailing

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkedMul64_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkedMul64_sound

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkCheckedShapeProduct_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkCheckedShapeProduct_sound

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkTensorDtypeShape_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkTensorDtypeShape_sound

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f4_divisibility_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f4_divisibility_iff

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f6_e2m3_divisibility_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f6_e2m3_divisibility_iff

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.reject_u64_wraparound_shape' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.reject_u64_wraparound_shape

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.alignHeaderLen_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.alignHeaderLen_safe

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.empty_and_scalar_safe_of_bounds_and_dtype' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.empty_and_scalar_safe_of_bounds_and_dtype

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.checkUniqueNames_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.checkUniqueNames_sound

/--
info: 'SafetensorsCodeCert.Proofs.Compositional.safetensors_header_valid_crown' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.Compositional.safetensors_header_valid_crown

/--
info: 'SafetensorsCodeCert.Proofs.Compositional.safetensors_tensor_lookup_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.Compositional.safetensors_tensor_lookup_safe

/--
info: 'SafetensorsCodeCert.Proofs.Compositional.safetensors_crown_inhabited' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.Compositional.safetensors_crown_inhabited

/--
info: 'SafetensorsCodeCert.Spec.allGoldenVectors_length' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Spec.allGoldenVectors_length

/--
info: 'SafetensorsCodeCert.Spec.allGoldenVectors_parity_certified' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Spec.allGoldenVectors_parity_certified

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.all_five_mutants_disproved' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.all_five_mutants_disproved
