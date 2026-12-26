# Blind Deep Review Report: `SafetensorsCodeCert v1.0.0`

**Verdict: PASS**  
**Reviewer:** Independent fresh-context read-only `research` Deep Reviewer (`Gemini 4 Neon XHigh`)  
**Blockers:** `0` · **Majors:** `1` (remediated pre-seal) · **Minors:** `6` (remediated pre-seal)

---

## Executive Audit Summary

Independent read-only audit of `safetensors-codecert` (`SafetensorsCodeCert v1.0.0`, targeting `huggingface/safetensors v0.8.0` commit `a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6`, `Apache-2.0`) across all five verification dimensions:

| Dimension | Audit Status | Verified Evidence |
| :--- | :---: | :--- |
| **1. Tier-1 Security Spec & Anti-Tautology** | **PASS** | `lean/SafetensorsCodeCert/Spec/SecuritySpec.lean` (`51` code LOC) imports only `Vendor.ConstellationCoreSingle` and `Spec.Types` (`0` references to `HeaderModel.lean`); all `10/10` predicates wired into `Proofs/` and `Challenge.lean`; all 22 `Dtype` variants, `bitsize`, `MAX_HEADER_SIZE = 100_000_000`, `N_LEN = 8`, `checked_mul`, `nbits % 8 == 0`, contiguous span loop, exact end coverage, and `prepare()` 8-byte alignment match upstream `safetensors/src/tensor.rs` (`v0.8.0`). |
| **2. Pure-`Init` Lean `4.37.0` Proofs, Non-Vacuity & `BugInjection`** | **PASS** | `0 sorry`, `0 admit`, `0 native_decide`, `0 Classical.choice`, `0 Quot.sound`, `0` Mathlib across all `30` project-owned positive modules (`31` total incl. vendored `ConstellationCoreSingle.lean`). `lean/VerifyAxioms.lean` pins `95/95` project-owned public theorems (`65 []`, `30 [propext]`). `lean/Challenge.lean` carries `30` anonymous `example`s + `30` `#guard_msgs` pins (`14 []`, `16 [propext]`). `BugInjection/All.lean` computes `liveMutantClauses` dynamically; `M01`–`M05` prove universal clean safety, witness separation, and Bool+Prop disproofs; `10/10` lowercase `lean/neg/neg_01..10.lean` controls fail semantically (`0 sorry`). |
| **3. Safe-Rust Harness & `M01`–`M05` Patches** | **PASS** | All `4/4` Rust files under `harness/` enforce `#![forbid(unsafe_code)]`; `harness/Cargo.toml` links unmodified `../third_party/safetensors/safetensors`. `golden_vectors_parity.rs` exercises live `SafeTensors::read_metadata` & `SafeTensors::deserialize` across `144` accept+reject vectors (`r = 1.0`, `max_abs_drift = 0.0`). All `5/5` diffs (`patches/M01..M05.diff`) pass `git apply --check` and achieve `5/5 PASS_BUG_CAUGHT` (`live_repo_unchanged = true`). |
| **4. Day-0 `ESC-01..10` Hardening & Python Scripts** | **PASS** | `scripts/trust_audit.py` uses `ast.parse`/`ast.walk`, interpolation-preserving Lean lexing (`s!"`/`m!"`/`r#"\"#`/`` ``Name ``), Anti-Goodhart vendor exclusion, and `17/17` hard-negative self-tests. `scripts/emit_exports.py` inserts `REPO_ROOT` onto `sys.path` and fails closed (`rc = 2`, `0` rows) on embargo latch. `rc purple audit-escapes --repo . --strict` reports `0` findings across `ESC-01`–`ESC-10`. |
| **5. Docs, Metadata & Cross-Artifact Consistency** | **PASS** | All metrics, theorem names, Dual-TCB counts, pins (`ConstellationCore v2.0.0` `318,445 B` / `70b26e3c...`, `safetensors v0.8.0` `4/4` LF SHA-256), `0` BOM, `0` CRLF, `0` host-path leaks, and UX budgets (`README.md <= 8,192 B`, `llms.txt <= 2,560 B`, `AGENTS.md <= 2,048 B`) verified. |

---

## Findings & Pre-Seal Remediations

- **M-01 (Major — Remediated):** `harness/tests/golden_vectors_parity.rs` `(Ok, Ok)` arm now short-circuits `if !v.expected_accept` to record an explicit mismatch and unconditionally return `actual_accept = true` (`!= v.lean_accept`), preventing unexpected acceptances on reject vectors from ever masking a parity failure or triggering subtraction underflow.
- **m-02 (Minor — Remediated):** `scripts/verify_all.py` axiom verification upgraded from denylist to strict positive allowlist (`does not depend on any axioms` or `depends on axioms: [propext]`, rejecting `Classical.choice`, `Quot.sound`, `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).
- **m-03 (Minor — Remediated):** `scripts/audit_live_safetensors.py` `SURFACE_CHECKS` split cleanly into explicit `M05_inverted_offset_guard` and `P3_subbyte_align_and_span_size` (`6/6` live guards verified).
- **m-04 (Minor — Remediated):** `scripts/trust_audit.py` `lean_axiom` regex hardened to `(?:^|[\s;\]])axiom\b` to cover semicolon-separated `axiom` declarations without spaces.
- **m-05 (Minor — Remediated):** `scripts/build_comparator.py` emits bit-identical `comparator.json`, `comparator/safetensors-codecert.json`, and `comparator/safetensors.json`.
- **m-06 (Minor — Remediated at Gate 5):** 2-pass `agy-verify --paranoid --palomar-ready --write-sha256sums` executed pre-commit to materialize `artifacts/paranoid_audit_receipt.json` and `SHA256SUMS.txt` (`5/5` kernels, `0` violations).
