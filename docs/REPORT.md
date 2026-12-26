# `SafetensorsCodeCert v1.0.0` Technical Report: Pure-`Init` Lean `4.37.0` & Safe-Rust Formal Verification of `huggingface/safetensors` (`v0.8.0`)

**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI · ORCID `0009-0007-1081-324X` · `https://jordanendres.com`)  
**AI Verification Assistance:** Gemini 4 Neon (XHigh) — all Lean proofs, disproofs, negative controls, `#![forbid(unsafe_code)]` Rust parity tests, isolated `TemporaryDirectory()` mutant runs, and 5-kernel replays were independently machine-checked.  
**Target Artifact:** `huggingface/safetensors` release tag **`v0.8.0`** (commit `a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6`, `Apache-2.0`), pinned read-only under gitignored `third_party/safetensors/` with LF-canonical SHA-256 locks in `artifacts/upstream_pin.json`.  
**Shared Verification Canon:** `ConstellationCore v2.0.0` (commit `f195c7e6e3f2d26ea8346d56290e245bbb4ab3a0`, `318,445 B` LF, SHA-256 `70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044`) vendored verbatim at `lean/Vendor/ConstellationCoreSingle.lean` and excluded from the project-owned Tier-1 denominator (`anti_goodhart_vendor_excluded = true`).  
**Non-Affiliation Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, or sponsored by Hugging Face, Inc., the `safetensors` maintainers or contributors, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio.

---

## 1. Threat Model & Scope (`huggingface/safetensors v0.8.0`)

`safetensors` is the zero-copy tensor serialization and `mmap` checkpoint format deployed across PyTorch, Hugging Face Transformers, vLLM, and Candle model-serving pipelines [1]. Because untrusted checkpoints are deserialized directly from raw byte slices and memory-mapped files, header-parsing defects translate immediately into four security failure classes:

1. **Header-Length DoS (`P1`, `M01`):** Oversized 8-byte little-endian header length prefixes `N > 100_000_000` (`MAX_HEADER_SIZE`) or truncated buffers `bufLen < 8 + N` in `SafeTensors::read_metadata` (`safetensors/src/tensor.rs`).
2. **Span Aliasing, Inversion & Polyglot Smuggling (`P2`, `M02`, `M04`, `M05`):** Overlapping `data_offsets` aliasing bytes across distinct tensors, inverted spans `start > stop` triggering arithmetic underflow in `e - s`, internal gaps, or unreferenced trailing payload bytes appended past `buffer_end + 8 + N`.
3. **64-Bit Shape Overflow & Sub-Byte Misalignment (`P3`, `M03`):** Wrapping multiplication on multi-dimensional tensor shapes (e.g., `[4294967296, 4294967296]` wrapping `2^64 ≡ 0 (mod 2^64)`) forging 0-byte spans for giant tensors, or misaligned sub-byte `F4` (4-bit) and `F6_E2M3` / `F6_E3M2` (6-bit) element counts failing `nbits % 8 == 0`.
4. **Alignment, Scalar/Empty Boundaries & Key Collisions (`P4`):** 8-byte header alignment padding (`prepare()`), zero-element (`0 ∈ shape`) and scalar (`shape = []`) boundary sizing, and separation of `"__metadata__"` from the unique tensor-name index table.

Defensive live auditing of unmodified `v0.8.0` (`scripts/audit_live_safetensors.py`) confirmed **0 unpatched upstream defects** (`CLEAR_PUBLIC_PATCHED_UPSTREAM`, `auto_embargo_latched = false`, `6/6` upstream guards verified on comment-stripped source).

---

## 2. Pure-`Init` Lean `4.37.0` 5-Pillar Proof Tower & Non-Vacuity

All project modules compile under Lean `4.37.0` [2] with `moreLeanArgs = ["-DwarningAsError=true", "-Dwarn.sorry=true"]`, `0` Mathlib dependencies, `0 sorryAx`, `0 native_decide`, `0 Classical.choice`, and `0 Quot.sound`. Every single one of the **95** project-owned public theorems audited in `lean/VerifyAxioms.lean` depends strictly on `<= {propext}` (**65** zero-axiom `[]`, **30** `[propext]`). Together with **438** vendored public theorems in `ConstellationCore v2.0.0`, the repository carries **533** public Lean theorems across **31** positive Lean modules (`30` project-owned + `1` vendored, **77/77** Lake jobs).

### 2.1 Five Certified Pillars (`P1`–`P5`)

- **Pillar 1 (`SafetensorsCodeCert.Proofs.HeaderFraming`):** Proves bidirectional framing soundness and completeness (`SafetensorsCodeCert.Proofs.HeaderFraming.checkHeaderFraming_iff`), exact header/data partition (`SafetensorsCodeCert.Proofs.HeaderFraming.header_data_partition_safe` via `ConstellationCore.ByteSec.prefix_suffix_partition_safe`), full-buffer tensor subwindow containment (`SafetensorsCodeCert.Proofs.HeaderFraming.tensor_slice_in_full_buffer` via `ConstellationCore.ByteSec.subwindow_safe`), and explicit rejections (`SafetensorsCodeCert.Proofs.HeaderFraming.reject_header_too_large`, `SafetensorsCodeCert.Proofs.HeaderFraming.reject_truncated_buffer`, `SafetensorsCodeCert.Proofs.HeaderFraming.reject_invalid_utf8`).
- **Pillar 2 (`SafetensorsCodeCert.Proofs.TensorSpanLayout`):** Proves per-tensor monotonicity and containment (`SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_bounds_sound`), pairwise disjointness via `ConstellationCore.MemLayout.spansDisjoint` and `ConstellationCore.CertComb.checkAllDistinctPairs_sound` (`SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_disjoint_sound`, `SafetensorsCodeCert.Proofs.TensorSpanLayout.checkSpansDisjointBool_sound`), exact hole-free contiguous coverage via `ConstellationCore.FinSum.listSum` (`SafetensorsCodeCert.Proofs.TensorSpanLayout.checkContiguousSpans_exact_coverage_sound`, `SafetensorsCodeCert.Proofs.TensorSpanLayout.spans_coverage_append_nonneg`), and zero trailing bytes (`SafetensorsCodeCert.Proofs.TensorSpanLayout.exact_buffer_end_zero_trailing`).
- **Pillar 3 (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow`):** Proves 64-bit `checked_mul` overflow immunity (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkedMul64_sound` via zero-choice `ConstellationCore.MemLayout.nat_mul_le_of_le_div`), arbitrary-rank shape product bounds (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkCheckedShapeProduct_sound`), 4D progressive division guard bridge (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.shape4d_checked_product_fits`), exact byte correspondence (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.checkTensorDtypeShape_sound`), exact sub-byte characterizations (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f4_divisibility_iff`, `SafetensorsCodeCert.Proofs.DtypeShapeOverflow.f6_e2m3_divisibility_iff`, `SafetensorsCodeCert.Proofs.DtypeShapeOverflow.byte_dtype_always_aligned`), and explicit 64-bit wraparound rejection (`SafetensorsCodeCert.Proofs.DtypeShapeOverflow.reject_u64_wraparound_shape`).
- **Pillar 4 (`SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors`):** Proves 8-byte serialized header alignment (`SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.alignHeaderLen_safe`, `SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.aligned_header_data_disjoint` via `ConstellationCore.MemLayout.alignPad_ge_and_aligned`), empty and scalar tensor safety (`SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.empty_and_scalar_safe_of_bounds_and_dtype`, `SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_subbyte_scalar_f4`), and unique tensor-name / `"__metadata__"` separation (`SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.checkUniqueNames_sound`, `SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_duplicate_adjacent_name`, `SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors.reject_metadata_key_in_tensors`).
- **Pillar 5 (`SafetensorsCodeCert.Proofs.Compositional` & `SafetensorsCodeCert.Proofs.NonVacuity`):** Proves the 4-pillar master crown `SafetensorsCodeCert.Proofs.Compositional.safetensors_header_valid_crown`, end-to-end tensor lookup safety `SafetensorsCodeCert.Proofs.Compositional.safetensors_tensor_lookup_safe`, and concrete non-vacuity inhabitation `SafetensorsCodeCert.Proofs.Compositional.safetensors_crown_inhabited` over `SafetensorsCodeCert.Proofs.NonVacuity.concreteValidCheckpoint` (`F32 [2, 2]` + sub-byte `F4 [1, 2]` + scalar `I64 []` + empty `U8 [0, 4]` with 8-byte aligned header and `"__metadata__"`). Every Tier-1 predicate in `lean/SafetensorsCodeCert/Spec/SecuritySpec.lean` is wired into proved theorems (`0` orphaned predicates, `ESC-01` & `ESC-05` clean).

### 2.2 Per-Module Axiom Audit Table (`lean/VerifyAxioms.lean`)

| Module Namespace | Public Theorems | Zero-Axiom `[]` | `[propext]` | Disallowed Axioms |
| :--- | :---: | :---: | :---: | :---: |
| `SafetensorsCodeCert.Spec` | 2 | 0 | 2 | 0 |
| `SafetensorsCodeCert.Proofs.HeaderFraming` | 8 | 6 | 2 | 0 |
| `SafetensorsCodeCert.Proofs.TensorSpanLayout` | 10 | 4 | 6 | 0 |
| `SafetensorsCodeCert.Proofs.DtypeShapeOverflow` | 9 | 1 | 8 | 0 |
| `SafetensorsCodeCert.Proofs.AlignmentAndEmptyTensors` | 9 | 7 | 2 | 0 |
| `SafetensorsCodeCert.Proofs.NonVacuity` | 6 | 3 | 3 | 0 |
| `SafetensorsCodeCert.Proofs.Compositional` | 3 | 0 | 3 | 0 |
| `SafetensorsCodeCert.BugInjection.Mutants.M01` | 9 | 8 | 1 | 0 |
| `SafetensorsCodeCert.BugInjection.Mutants.M02` | 10 | 9 | 1 | 0 |
| `SafetensorsCodeCert.BugInjection.Mutants.M03` | 9 | 8 | 1 | 0 |
| `SafetensorsCodeCert.BugInjection.Mutants.M04` | 9 | 8 | 1 | 0 |
| `SafetensorsCodeCert.BugInjection.Mutants.M05` | 9 | 9 | 0 | 0 |
| `SafetensorsCodeCert.BugInjection` | 2 | 2 | 0 | 0 |
| **Total Project-Owned Public Theorems** | **95** | **65** | **30** | **0** |

`lean/Challenge.lean` restates **30** anonymous headline examples and pins **30** theorems (**14** `[]`, **16** `[propext]`) verified across `5/5` independent Lean 4 kernels (`con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`). All **10/10** lowercase semantic negative controls (`lean/neg/neg_01_*.lean` .. `lean/neg/neg_10_*.lean`) fail kernel checking (`rc = 1`, `proved that the proposition ... is false`) with `0` `sorry`.

---

## 3. Live Safe-Rust Parity (`144 / 144`) & `5 / 5` Isolated `BugInjection` Mutants

### 3.1 `144`-Vector Live Differential Parity (`#![forbid(unsafe_code)]`)

`lean/EmitGoldenVectors.lean` emits **144** deterministic golden vectors (`64` accept + `80` reject; certified via `SafetensorsCodeCert.Spec.allGoldenVectors_length` and `SafetensorsCodeCert.Spec.allGoldenVectors_parity_certified`) to `artifacts/golden_vectors.json` using `ConstellationCore.WireJson`. The `#![forbid(unsafe_code)]` Rust harness (`harness/tests/golden_vectors_parity.rs`) synthesizes real binary `.safetensors` wire buffers and calls unmodified `safetensors::SafeTensors::deserialize` and `SafeTensors::read_metadata` directly across all 22 `v0.8.0` dtypes and every rejection error variant:

- **Matched:** `144 / 144` (`64` accept + `80` reject, `0` mismatches)
- **Agreement & Correlation:** `agreement_rate = 1.0`, `pearson_r = 1.0`, `max_abs_drift = 0.0`
- **Safety & Embargo:** `forbid_unsafe_code = true` (`0` `unsafe`), `zero_day_embargo_triggered = false`, `PASS_EXACT_PARITY`

### 3.2 `5 / 5` `BugInjection/Mutants/` Disproofs & Isolated `TemporaryDirectory()` Catch Matrix

Following mutation-based verification testing principles [3], every mutant ships a `0 sorry` Lean witness, universal clean-safety non-vacuity separation, constructive disproof (`SafetensorsCodeCert.BugInjection.all_five_mutants_disproved`), a `git apply --check`-verified unified diff against `safetensors/src/tensor.rs`, and an isolated `TemporaryDirectory()` Rust witness run (`rc trust-audit cve-reintro`, `live_repo_unchanged = true`, `W3 pearson_r = 1.0`):

| Mutant | Pillar | Surgical Upstream Mutation (`tensor.rs`) | Lean Disproof Theorem | Canonical `WITNESS_*` Token | Isolated TempDir Verdict |
| :---: | :---: | :--- | :--- | :--- | :---: |
| `M01` | `P1` | Drop `if n > MAX_HEADER_SIZE` cap | `SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe` | `WITNESS_M01_HEADER_DOS_BYPASS` | `PASS_BUG_CAUGHT` (`rc = 101`) |
| `M02` | `P2` | Relax `s != start` to `s > start` | `SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe` | `WITNESS_M02_SPAN_OVERLAP_BYPASS` | `PASS_BUG_CAUGHT` (`rc = 101`) |
| `M03` | `P3` | Replace `checked_mul` with `wrapping_mul` | `SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe` | `WITNESS_M03_SHAPE_OVERFLOW_BYPASS` | `PASS_BUG_CAUGHT` (`rc = 101`) |
| `M04` | `P2` | Relax `buffer_end + N_LEN + n != buffer_len` to `>` | `SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe` | `WITNESS_M04_TRAILING_PAYLOAD_BYPASS` | `PASS_BUG_CAUGHT` (`rc = 101`) |
| `M05` | `P2`/`P4` | Drop `|| e < s` inverted-offset guard | `SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe` | `WITNESS_M05_INVERTED_OFFSET_BYPASS` | `PASS_BUG_CAUGHT` (`rc = 101`) |

---

## 4. Anti-Goodhart Dual-TCB & Day-0 `ESC-01..10` Immunity

Across **42** scanned source files (`41` project-owned + `1` vendored canon), `scripts/trust_audit.py` enforces an Anti-Goodhart project-owned Tier-1 boundary of **`1.0137%`** (`51 / 5,031` project-owned code LOC, strictly `<= 5.00%`; transitive import closure `SecuritySpec.lean + Types.lean` = `150 / 5,031` = **`2.9815%`** `<= 5.00%`; full 5-strata repo sum including `5,726` LOC excluded vendored canon = `10,757` LOC, `0.4741%`). All **17/17** hard-negative self-tests pass (`ast.parse`/`ast.walk` Python scanner, `s!"`/`m!"`/`r#"\"#`/`` ``Name `` Lean lexer, `#![forbid(unsafe_code)]` Rust scanner, vendor-exclusion guard, and `rc == 0` silent-pass mirage rejection), `rc trust-audit boundary` passes at `beta_audit = 0.0`, `rc trust-audit reuse-audit --require-core-pin --strict` confirms `PIN_VERIFIED` with `0` duplicate candidates, and `rc purple audit-escapes --repo . --strict` reports **`0` findings across `ESC-01`–`ESC-10`**. See [`docs/TRUSTED_BASE.md`](TRUSTED_BASE.md) for the complete stratum breakdown and explicit modeling assumptions.

---

## References

1. Hugging Face, "`safetensors`: Simple, safe way to store and distribute tensors," Version `v0.8.0` (commit `a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6`, Apache-2.0), GitHub, 2026. Available: https://github.com/huggingface/safetensors/releases/tag/v0.8.0
2. Leonardo de Moura and Sebastian Ullrich, "The Lean 4 Theorem Prover and Programming Language," in *Automated Deduction – CADE 28*, Lecture Notes in Computer Science, vol. 12699, Springer, 2021, pp. 625–635. DOI: https://doi.org/10.1007/978-3-030-79876-5_37
3. Richard A. DeMillo, Richard J. Lipton, and Frederick G. Sayward, "Hints on Test Data Selection: Help for the Practicing Programmer," *Computer*, vol. 11, no. 4, pp. 34–41, 1978. DOI: https://doi.org/10.1109/C-M.1978.218136
4. Jordan D. Endres, "`ConstellationCore`: Shared Pure-Init Lean 4 Verification Canon," Zenodo Concept Record, 2026. DOI: https://doi.org/10.5281/zenodo.25448872
5. Jordan D. Endres, "`RusshCodeCert`: Pure-Init Lean 4.37.0 & Safe Rust Real-Code Formal Verification Suite for `Eugeny/russh` (`v0.67.1`)," Zenodo, 2026. DOI: https://doi.org/10.5281/zenodo.25631993
