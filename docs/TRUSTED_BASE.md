# Trusted Computing Base & Dual-TCB Audit (`SafetensorsCodeCert v1.0.0`)

This document specifies the exact Anti-Goodhart Dual-TCB boundary, scanner hardening guarantees,
`scripts/trust_audit.py` vs. `rc trust-audit boundary` reconciliation, and explicit modeling
assumptions for `SafetensorsCodeCert` targeting `huggingface/safetensors v0.8.0`
(`a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6`, `Apache-2.0`).

---

## 1. Anti-Goodhart 4-Strata Project-Owned TCB (`<= 5.00%` Cap)

Vendored `lean/Vendor/ConstellationCoreSingle.lean` (`v2.0.0`, commit `f195c7e6e3f2d26ea8346d56290e245bbb4ab3a0`,
`318,445 B` LF, SHA-256 `70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044`) is
**strictly excluded** from the project-owned Tier-1 denominator (`anti_goodhart_vendor_excluded = true`)
so external shared-canon lines cannot dilute the human-auditable security specification ratio.

| Stratum | Scope | Files | Code LOC | Share of Project-Owned (`5,031` LOC) |
| :--- | :--- | :---: | :---: | :---: |
| **Stratum 1: Tier-1 Security Spec** | `lean/SafetensorsCodeCert/Spec/SecuritySpec.lean` | 1 | **51** | **1.0137%** (`<= 5.00%` PASS) |
| **Stratum 2: Tier-2 Executable Models** | `HeaderModel.lean` (`66`), `Types.lean` (`99`), `VectorSchema.lean` (`301`) | 3 | **466** | **9.2626%** |
| **Stratum 3: Disjoint Lean Proofs** | `Proofs/*`, `BugInjection/*`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, root | 26 | **1,831** | **36.3944%** |
| **Stratum 4: Safe Host Code** | `#![forbid(unsafe_code)]` Rust harness (`4` files) + Python scripts & tests (`7` files) | 11 | **2,683** | **53.3294%** |
| **4-Strata Project-Owned Total** | Exact disjoint partition (`51 + 466 + 1,831 + 2,683`) | **41** | **5,031** | **100.0000%** |

- **Transitive Tier-1 Import Closure (`SecuritySpec.lean + Types.lean`):** `51 + 99 = 150` LOC = **`2.9815%`** of project-owned LOC (strictly `<= 5.00%`).
- **Orphaned Tier-1 Predicates:** `0` — every `def`/`abbrev` in `SecuritySpec.lean` is wired into proved theorems in `Proofs/` and pinned in `Challenge.lean` and `VerifyAxioms.lean` (`ESC-01` clean).

## 2. Transparent 5-Strata Full-Repository Accounting

| Stratum | Files | Code LOC | Share of Full Repo (`10,757` LOC) |
| :--- | :---: | :---: | :---: |
| Project-Owned Strata 1–4 | 41 | 5,031 | 46.7695% |
| **Stratum 5: Vendored Canon (`ConstellationCore v2.0.0`, excluded from Tier-1 cap)** | 1 | 5,726 | 53.2305% |
| **5-Strata Full-Repository Total** | **42** | **10,757** | **100.0000%** (Tier-1 = `0.4741%`) |

## 3. Reconciliation: `scripts/trust_audit.py` vs. `rc trust-audit boundary`

Both scanners agree identically on the full-repository code LOC total (`10,757` LOC) and report
`0` Lean proof holes (`sorry_count = 0`), `0` Rust `unsafe` usages, and `0` forbidden Python calls:

| Scanner | Full-Repo LOC | Tier-1 / `beta_audit` | Notes |
| :--- | :---: | :---: | :--- |
| `scripts/trust_audit.py boundary` | `10,757` (`5,031` owned) | `1.0137%` owned (`2.9815%` transitive) | Counts `Spec/SecuritySpec.lean` (`51` LOC) explicitly as Stratum 1 human-audit surface; excludes `lean/Vendor/` from denominator. |
| `rc trust-audit boundary . --exclude-dir third_party --exclude-dir neg` | `10,757` | `beta_audit = 0.0` (`0.00%`) | Classifies Pure-`Init` Lean proofs (`0 sorry`) and `#![forbid(unsafe_code)]` Rust as machine-checked / safe; `PASS_BOUNDARY_WITHIN_BUDGET`. |

## 4. Scanner Hardening & `17 / 17` Hard-Negative Self-Tests (`ESC-02`)

`scripts/trust_audit.py self-test` executes **17** adversarial negative controls covering:
1. Lean 4 interpolation-preserving lexing (`s!"{sorry}"`, `m!"{sorry}"`, raw strings `r#"\"#`, same-line `"--"` strings, single-line `'\"'` char literals, primed identifiers `s'`, `@[inline] axiom`, and zero false positives on `` ``sorryAx `` Name literals).
2. Rust comment-and-literal-masked scanning (`"/*"` string literals, `'\"'` char literals, string- and comment-spoofed `#![forbid(unsafe_code)]`).
3. Python `ast.parse` / `ast.walk` scanning with zero file exemptions (aliased & multiline `eval` caught; `"eval(...)"` inside string literals permitted).
4. Anti-Goodhart vendor exclusion (`500`-LOC vendored canon cannot rescue a `10%` Tier-1 breach).
5. Fail-closed production `classify_reintro_result` checks (`rc == 0` echoing `WITNESS_*` -> `FAIL_SILENT_PASS_MIRAGE`; `error[E...]` echoing `WITNESS_*` -> `FAIL_COMPILE_ERROR_NOT_WITNESS`).

## 5. Modeling Boundaries & Explicit Assumptions

- **Direct-Crate Live Coverage (`100%` `direct_public_crate_api`, `0` `build.rs` Slice Extractions):** All `144` golden vectors and all `5/5` mutant witnesses invoke unmodified `third_party/safetensors` (`SafeTensors::read_metadata` and `SafeTensors::deserialize`) directly under `#![forbid(unsafe_code)]`.
- **64-Bit Platform Assumption (`usize == u64`):** `USIZE_MAX_64 = 2^64 - 1` models 64-bit targets (`x86_64` / `aarch64`), matching `safetensors`' production deployment environments. On 32-bit targets `usize::try_from(u64)` and `usize::checked_mul` enforce strictly tighter `2^32 - 1` caps.
- **UTF-8 & JSON Parser Boundary:** `HeaderFramingSafe` treats `core::str::from_utf8` and `serde_json::from_str` validity as boolean oracle inputs (`utf8Valid`, `jsonValid`) while `harness/tests/golden_vectors_parity.rs` exercises the live Rust `core::str::from_utf8` and `serde_json` parsers on invalid UTF-8 (`V076`–`V078`), malformed JSON (`V079`–`V084`, `V139`–`V142`), and duplicate JSON keys (`V137`–`V138`).
- **Duplicate JSON Keys & `Metadata::new`:** In `serde_json` deserializing into `HashMap<String, TensorInfo>`, duplicate tensor keys with distinct contiguous spans (`[0, 4]` and `[4, 8]`) drop the earlier entry and fail `Metadata::validate` with `InvalidOffset` (verified live in `V137`–`V138`). Duplicate tensor keys with identical spans would overwrite in `HashMap` during JSON parsing; our Lean Tier-1 `UniqueNamesAndMetaSeparated` models the stricter unique-name invariant required for bijective `index_map` indexing.
- **Lazy Slicing (`slice.rs`) & File I/O (`mmap`):** `SafetensorsCodeCert v1.0.0` formally certifies the deserialization and header-layout kernel (`SafeTensors::read_metadata`, `Metadata::validate`, `Dtype::bitsize`, `prepare()` 8-byte header alignment, and `SafeTensors::tensor` slice containment). `SliceIterator` strided sub-slicing (`slice.rs`) and OS `mmap` / macOS `F_NOCACHE` file I/O are outside the formal model and tracked as disjoint Harbor 1.3 seeds in `artifacts/codecert_bench_seeds.json`.
- **Trusted Tooling Base:** Lean `4.37.0` kernel (independently cross-checked by `5/5` Palomar kernels: `con-leche`, `con-ron`, `lean-kernel-challenge`, `leanchecker-paranoid`, `nanoda_bin`), `rustc` / `cargo`, `serde` / `serde_json`, and Python 3 runtime.
