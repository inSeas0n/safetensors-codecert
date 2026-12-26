import SafetensorsCodeCert

/-!
# Exact Axiom Audit (`VerifyAxioms.lean`)

Asserts every public project-owned theorem in `SafetensorsCodeCert` uses strictly
`<= {propext}` (`0 Classical.choice`, `0 Quot.sound`, `0 sorryAx`, `0 native_decide`).
-/

/--
info: 'SafetensorsCodeCert.BugInjection.liveMutantClauses_all_pass' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.liveMutantClauses_all_pass

/--
info: 'SafetensorsCodeCert.BugInjection.all_five_mutants_disproved' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.all_five_mutants_disproved

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_violates_header_cap' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_violates_header_cap

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.clean_always_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.clean_always_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.nonvacuous_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.nonvacuous_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.validator_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.validator_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_clean_rejects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_clean_rejects

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_buggy_accepts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_buggy_accepts

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_clean_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_clean_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_buggy_unsafe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M01.witnessM01_buggy_unsafe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_violates_disjointness' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_violates_disjointness

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.clean_always_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.clean_always_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.nonvacuous_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.nonvacuous_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.validator_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.validator_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_clean_rejects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_clean_rejects

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_buggy_accepts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_buggy_accepts

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_not_disjoint' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_not_disjoint

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_clean_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_clean_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_buggy_unsafe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M02.witnessM02_buggy_unsafe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_violates_dtype_shape_exact' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_violates_dtype_shape_exact

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.clean_always_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.clean_always_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.nonvacuous_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.nonvacuous_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.validator_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.validator_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_clean_rejects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_clean_rejects

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_buggy_accepts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_buggy_accepts

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_clean_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_clean_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_buggy_unsafe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M03.witnessM03_buggy_unsafe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_violates_exact_coverage' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_violates_exact_coverage

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.clean_always_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.clean_always_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.nonvacuous_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.nonvacuous_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.validator_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.validator_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_clean_rejects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_clean_rejects

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_buggy_accepts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_buggy_accepts

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_clean_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_clean_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_buggy_unsafe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M04.witnessM04_buggy_unsafe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_violates_span_monotone' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_violates_span_monotone

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.clean_always_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.clean_always_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.nonvacuous_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.nonvacuous_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.validator_separation' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.validator_separation

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_clean_rejects' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_clean_rejects

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_buggy_accepts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_buggy_accepts

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_clean_safe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_clean_safe

/--
info: 'SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_buggy_unsafe' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.BugInjection.Mutants.M05.witnessM05_buggy_unsafe

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.shapeProduct_zero_of_mem_zero' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.shapeProduct_zero_of_mem_zero

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.shapeProduct_scalar' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.shapeProduct_scalar

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.alignHeaderLen_safe' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.alignHeaderLen_safe

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.aligned_header_data_disjoint' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.aligned_header_data_disjoint

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.empty_and_scalar_safe_of_bounds_and_dtype' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.empty_and_scalar_safe_of_bounds_and_dtype

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_subbyte_scalar_f4' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_subbyte_scalar_f4

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.checkUniqueNames_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.checkUniqueNames_sound

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_duplicate_adjacent_name' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_duplicate_adjacent_name

/--
info: 'SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_metadata_key_in_tensors' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_metadata_key_in_tensors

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
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkedMul64_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkedMul64_sound

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkCheckedShapeProductAux_sound' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkCheckedShapeProductAux_sound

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
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.byte_dtype_always_aligned' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.byte_dtype_always_aligned

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.reject_u64_wraparound_shape' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.reject_u64_wraparound_shape

/--
info: 'SafetensorsCodeCert.Proofs.DtypeShapeOverflow.shape4d_checked_product_fits' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.DtypeShapeOverflow.shape4d_checked_product_fits

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_sound' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_sound

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_complete' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_complete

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
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.reject_truncated_buffer' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.reject_truncated_buffer

/--
info: 'SafetensorsCodeCert.Proofs.HeaderFraming.reject_invalid_utf8' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.HeaderFraming.reject_invalid_utf8

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.concreteValidCheckpoint_validates' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.concreteValidCheckpoint_validates

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.concreteValidCheckpoint_aligned' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.concreteValidCheckpoint_aligned

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.p1_header_framing_inhabited' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.p1_header_framing_inhabited

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.p2_span_layout_inhabited' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.p2_span_layout_inhabited

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.p3_f4_subbyte_inhabited' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.p3_f4_subbyte_inhabited

/--
info: 'SafetensorsCodeCert.Proofs.NonVacuity.p4_alignment_and_names_inhabited' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.NonVacuity.p4_alignment_and_names_inhabited

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_cursor_le' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_cursor_le

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_member_bounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_member_bounds

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_disjoint' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_disjoint

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_exact_sum' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpansAux_exact_sum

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
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.spans_coverage_append_nonneg' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.spans_coverage_append_nonneg

/--
info: 'SafetensorsCodeCert.Proofs.TensorSpanLayout.exact_buffer_end_zero_trailing' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms SafetensorsCodeCert.Proofs.TensorSpanLayout.exact_buffer_end_zero_trailing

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
