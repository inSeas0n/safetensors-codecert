#!/usr/bin/env python3
"""Comprehensive verification and anti-regression test suite for SafetensorsCodeCert v1.0.0."""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
from pathlib import Path

from scripts.audit_live_safetensors import run_live_audit
from scripts.build_comparator import (
    collect_challenge_theorems,
    collect_file_sha256,
    compute_comparator_hash,
)
from scripts.trust_audit import run_boundary_audit, run_self_tests, strip_lean_preserving_interpolations

REPO_ROOT = Path(__file__).resolve().parent.parent
EXPECTED_VENDOR_BYTES = 318445
EXPECTED_VENDOR_SHA256 = "70b26e3c3f774b0b06b71ea53a3c6af8cd9599fa52db77fc4a46f228d2df3044"

ALLOWED_PUBLIC_CODECERT_SLUGS: frozenset[str] = frozenset(
    {
        "safetensors-codecert",
        "rustls-codecert",
        "russh-codecert",
        "iroh-codecert",
        "libcrux-codecert",
        "wasmtime-codecert",
        "llama-cpp-codecert",
    }
)

# Split fragments so this test file never false-triggers workstation-path leak scans.
_HOST_LEAK_RE = re.compile(
    r"(?:[A-Za-z]:[/\\]+(?:Us"
    r"ers|Anti"
    r"gravity)|App"
    r"Data[/\\]+Lo"
    r"cal[/\\]+Te"
    r"mp)"
)
_CODECERT_SLUG_RE = re.compile(r"\b[a-z0-9][a-z0-9_-]*-codecert\b")


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _collect_defined_lean_identifiers() -> tuple[set[str], set[str]]:
    """Collect every defined Lean identifier (leaf + FQN) under lean/SafetensorsCodeCert/
    and every theorem audited in lean/VerifyAxioms.lean."""
    lean_pkg = REPO_ROOT / "lean" / "SafetensorsCodeCert"
    defined: set[str] = set()
    decl_re = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*"
        r"(?:def|abbrev|theorem|lemma|structure|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b"
    )
    ns_re = re.compile(r"^\s*namespace\s+([A-Za-z0-9_.]+)")
    for lf in sorted(lean_pkg.rglob("*.lean")):
        ns = ""
        for _, code in strip_lean_preserving_interpolations(lf.read_text(encoding="utf-8")):
            m_ns = ns_re.match(code)
            if m_ns:
                ns = m_ns.group(1)
            m_decl = decl_re.match(code)
            if m_decl:
                leaf = m_decl.group(1)
                defined.add(leaf)
                if ns:
                    defined.add(f"{ns}.{leaf}")
                    parts = ns.split(".")
                    for idx in range(len(parts)):
                        defined.add(".".join(parts[idx:]) + "." + leaf)
    va_text = (REPO_ROOT / "lean" / "VerifyAxioms.lean").read_text(encoding="utf-8")
    audited = set(re.findall(r"#print axioms\s+([A-Za-z0-9_.']+)", va_text))
    for fqn in list(audited):
        audited.add(fqn.split(".")[-1])
    return defined, audited


def test_constellation_core_v2_pin_exact() -> None:
    vendor = REPO_ROOT / "lean" / "Vendor" / "ConstellationCoreSingle.lean"
    assert vendor.is_file()
    lf_bytes = vendor.read_bytes().replace(b"\r\n", b"\n")
    assert len(lf_bytes) == EXPECTED_VENDOR_BYTES
    assert hashlib.sha256(lf_bytes).hexdigest() == EXPECTED_VENDOR_SHA256

    pin = json.loads((REPO_ROOT / "artifacts" / "constellation_core_pin.json").read_text(encoding="utf-8"))
    assert pin["version"] == "2.0.0"
    assert pin["tag"] == "v2.0.0"
    assert pin["bytes"] == EXPECTED_VENDOR_BYTES
    assert pin["sha256"] == EXPECTED_VENDOR_SHA256
    assert pin["anti_goodhart_vendor_excluded"] is True
    assert set(pin["pillars_consumed"]) == {
        "ConstellationCore.MemLayout",
        "ConstellationCore.ByteSec",
        "ConstellationCore.FinSum",
        "ConstellationCore.WireJson",
        "ConstellationCore.CertComb",
        "ConstellationCore.BugCert",
    }


def test_upstream_pin_lf_sha256_complete() -> None:
    pin = json.loads((REPO_ROOT / "artifacts" / "upstream_pin.json").read_text(encoding="utf-8"))
    assert pin["upstream_repo"] == "https://github.com/huggingface/safetensors"
    assert pin["upstream_tag"] == "v0.8.0"
    assert pin["upstream_commit"] == "a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6"
    assert pin["license"] == "Apache-2.0"
    expected_paths = {
        "safetensors/Cargo.toml",
        "safetensors/src/lib.rs",
        "safetensors/src/slice.rs",
        "safetensors/src/tensor.rs",
    }
    assert set(pin["file_sha256"].keys()) == expected_paths
    assert {f["path"] for f in pin["files"]} == expected_paths

    up_root = REPO_ROOT / "third_party" / "safetensors"
    if up_root.is_dir():
        for entry in pin["files"]:
            rel = entry["path"]
            fp = up_root / rel
            assert fp.is_file(), f"missing pinned upstream file: {rel}"
            raw = fp.read_bytes().replace(b"\r\n", b"\n")
            assert len(raw) == entry["lf_bytes"]
            sha = hashlib.sha256(raw).hexdigest()
            assert sha == entry["sha256_lf"] == pin["file_sha256"][rel]


def test_verify_axioms_and_challenge_zero_choice_zero_quot() -> None:
    for fname in ("VerifyAxioms.lean", "Challenge.lean"):
        txt = (REPO_ROOT / "lean" / fname).read_text(encoding="utf-8")
        info_lines = [ln.strip() for ln in txt.splitlines() if ln.strip().startswith("info: '")]
        assert len(info_lines) >= 30
        for line in info_lines:
            assert "Classical.choice" not in line, f"Disallowed axiom in {fname}: {line}"
            assert "Quot.sound" not in line, f"Disallowed axiom in {fname}: {line}"
            assert "sorryAx" not in line, f"sorryAx in {fname}: {line}"
            assert "Lean.ofReduceBool" not in line, f"ofReduceBool in {fname}: {line}"
            assert "Lean.trustCompiler" not in line, f"trustCompiler in {fname}: {line}"
            assert (
                "does not depend on any axioms" in line
                or "depends on axioms: [propext]" in line
            ), f"Unexpected axiom line in {fname}: {line}"


def test_comparator_parity_and_hash() -> None:
    comp_root = REPO_ROOT / "comparator.json"
    comp_sub = REPO_ROOT / "comparator" / "safetensors-codecert.json"
    assert comp_root.read_bytes().replace(b"\r\n", b"\n") == comp_sub.read_bytes().replace(b"\r\n", b"\n")
    doc = json.loads(comp_root.read_text(encoding="utf-8"))
    assert doc["schema_version"] == "palomar-comparator-v1"
    assert doc["solution_module"] == "SafetensorsCodeCert"
    assert doc["permitted_axioms"] == ["propext"]
    assert doc["comparator_hash"] == compute_comparator_hash(REPO_ROOT)
    assert doc["file_sha256"] == collect_file_sha256(REPO_ROOT)
    assert doc["theorem_names"] == collect_challenge_theorems(REPO_ROOT)
    assert doc["paranoid_kernel_receipt"]["paranoid_theorems_checked"] == len(doc["theorem_names"])


def test_negative_controls_lowercase_ntfs_safe_and_zero_sorry() -> None:
    neg_dir = REPO_ROOT / "lean" / "neg"
    # NTFS case-safe uppercase absence check
    assert [p.name for p in neg_dir.glob("*.lean") if p.name.startswith("Neg")] == []
    neg_files = sorted(p for p in neg_dir.glob("*.lean") if p.name.startswith("neg_"))
    assert len(neg_files) == 10
    for nf in neg_files:
        txt = nf.read_text(encoding="utf-8")
        stripped = "\n".join(code for _, code in strip_lean_preserving_interpolations(txt))
        assert not re.search(r"\b(?:sorry|sorryAx|admit)\b", stripped), f"sorry/admit in {nf.name}"
        assert "import SafetensorsCodeCert" in stripped


def test_dynamic_sorry_rejection_in_tmp_path(tmp_path: Path) -> None:
    probe = tmp_path / "sorry_probe.lean"
    probe.write_text("theorem bad_sorry : False := sorry\n", encoding="utf-8", newline="\n")
    env = os.environ.copy()
    env["ELAN_NO_UPDATE"] = "1"
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    r = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", "-Dwarn.sorry=true", str(probe)],
        cwd=str(REPO_ROOT / "lean"),
        env=env,
        capture_output=True,
        text=True,
    )
    assert r.returncode != 0
    assert "sorry" in (r.stdout + r.stderr).lower()


def test_golden_vectors_and_rust_parity_counts_locked() -> None:
    gv = json.loads((REPO_ROOT / "artifacts" / "golden_vectors.json").read_text(encoding="utf-8"))
    pr = json.loads((REPO_ROOT / "artifacts" / "rust_parity_receipt.json").read_text(encoding="utf-8"))
    total = int(gv["total_vectors"])
    assert total == 144 and total >= 128
    assert gv["accept_vectors"] == 64 and gv["reject_vectors"] == 80
    assert len(gv["vectors"]) == total
    assert pr["total_vectors"] == total
    assert pr["checked_vectors"] == total
    assert pr["matched"] == total
    assert pr["mismatches"] == 0
    assert pr["agreement_rate"] == 1.0
    assert pr["pearson_r"] == 1.0
    assert pr["max_abs_drift"] == 0.0
    assert pr["forbid_unsafe_code"] is True
    assert pr["zero_day_embargo_triggered"] is False
    assert pr["status"] == "PASS_EXACT_PARITY"

    for doc_rel in ("README.md", "llms.txt", "docs/REPORT.md", "formalization.yaml"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        assert str(total) in txt, f"golden vector count {total} missing from {doc_rel}"


def test_mutants_patches_exports_and_disjoint_harbor_seeds() -> None:
    spec = json.loads((REPO_ROOT / "artifacts" / "cve_reintro_spec.json").read_text(encoding="utf-8"))
    hf = json.loads((REPO_ROOT / "artifacts" / "hf_bug_injection_export.json").read_text(encoding="utf-8"))
    reintro = json.loads((REPO_ROOT / "artifacts" / "rc_cve_reintro_receipt.json").read_text(encoding="utf-8"))
    seeds = json.loads((REPO_ROOT / "artifacts" / "codecert_bench_seeds.json").read_text(encoding="utf-8"))

    assert len(spec["cases"]) == 5
    assert len(hf["rows"]) == 5
    assert hf["auto_embargo_latched"] is False
    assert hf["embargo_status"] == "clear_public_patched_upstream"
    assert reintro["live_repo_unchanged"] is True
    assert len(reintro["cases"]) == 5
    assert all(c["verdict"] == "PASS_BUG_CAUGHT" for c in reintro["cases"])

    for s_case, h_row, r_case in zip(spec["cases"], hf["rows"], reintro["cases"], strict=True):
        assert s_case["case_id"] == h_row["bug_id"] == h_row["case_id"] == r_case["case_id"]
        patch_p = REPO_ROOT / s_case["patch"]
        assert patch_p.is_file()
        sha = _lf_sha256(patch_p)
        assert sha == s_case["patch_sha256"] == h_row["patch_sha256"]
        assert (REPO_ROOT / h_row["lean_file"]).is_file()
        assert s_case["expected_witness_token"] == h_row["witness_token"]

    assert seeds["harbor_schema_version"] == "1.3"
    assert seeds["total_seeds"] == 4
    core_ids = {r["advisory_id"] for r in hf["rows"]}
    up_root = REPO_ROOT / "third_party" / "safetensors"
    for seed in seeds["seeds"]:
        assert seed["advisory_id"] not in core_ids
        assert seed["ghsa_id"] is None
        for sym in seed["target_symbols"]:
            assert "::" not in sym, f"Harbor symbol must be bare leaf identifier: {sym}"
        if up_root.is_dir():
            combined = "\n".join(
                (up_root / rel).read_text(encoding="utf-8") for rel in seed["target_files"]
            )
            for sym in seed["target_symbols"]:
                assert sym in combined, f"Seed symbol {sym} missing in pinned upstream"


def test_standalone_cli_embargo_without_pythonpath(tmp_path: Path) -> None:
    fake_repo = tmp_path / "embargo_repo"
    (fake_repo / "artifacts").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "artifacts" / "upstream_pin.json", fake_repo / "artifacts" / "upstream_pin.json")
    env = os.environ.copy()
    env.pop("PYTHONPATH", None)
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    proc = subprocess.run(
        ["python", str(REPO_ROOT / "scripts" / "emit_exports.py"), "--repo", str(fake_repo)],
        env=env,
        capture_output=True,
        text=True,
    )
    assert proc.returncode == 2
    out = json.loads((fake_repo / "artifacts" / "hf_bug_injection_export.json").read_text(encoding="utf-8"))
    assert out["auto_embargo_latched"] is True
    assert out["total_rows"] == 0
    assert out["rows"] == []


def test_live_audit_latches_embargo_on_missing_guard(tmp_path: Path) -> None:
    up_src = REPO_ROOT / "third_party" / "safetensors"
    if not up_src.is_dir():
        return
    fake_repo = tmp_path / "mutated_repo"
    (fake_repo / "artifacts").mkdir(parents=True)
    shutil.copy2(REPO_ROOT / "artifacts" / "upstream_pin.json", fake_repo / "artifacts" / "upstream_pin.json")
    dst_up = fake_repo / "third_party" / "safetensors" / "safetensors"
    shutil.copytree(up_src / "safetensors", dst_up)
    tensor_rs = dst_up / "src" / "tensor.rs"
    mutated = tensor_rs.read_text(encoding="utf-8").replace("if n > MAX_HEADER_SIZE {", "if false {")
    tensor_rs.write_text(mutated, encoding="utf-8", newline="\n")
    rep = run_live_audit(fake_repo)
    assert rep["ok"] is False
    assert rep["auto_embargo_latched"] is True
    assert rep["unpatched_defects_found"] >= 1


def test_trust_audit_self_tests_ast_scanner_and_dual_tcb_parity() -> None:
    st = run_self_tests()
    assert st["ok"] is True
    assert st["passed"] == st["total"] >= 14

    audit_src = (REPO_ROOT / "scripts" / "trust_audit.py").read_text(encoding="utf-8")
    assert "token" + "ize" not in audit_src.lower()

    live = run_boundary_audit(REPO_ROOT)
    disk = json.loads((REPO_ROOT / "artifacts" / "trust_boundary_report.json").read_text(encoding="utf-8"))
    assert live["ok"] is True and disk["ok"] is True
    assert live["anti_goodhart_vendor_excluded"] is True
    assert live["tier1_spec_loc"] == disk["tier1_spec_loc"] > 0
    assert live["project_owned_loc"] == disk["project_owned_loc"]
    assert live["full_repo_loc"] == disk["full_repo_loc"]
    assert live["four_strata_project_owned"]["tier1_pct_project_owned"] <= 5.0
    assert live["four_strata_project_owned"]["transitive_tier1_pct_project_owned"] <= 5.0


def test_docs_backticked_lean_identifiers_exist_verbatim() -> None:
    defined, audited = _collect_defined_lean_identifiers()
    # Match any backticked qualified SafetensorsCodeCert.* identifier or Lean theorem/def name
    fqn_re = re.compile(r"`(SafetensorsCodeCert\.[A-Za-z0-9_.']+)`")
    thm_like_re = re.compile(r"`((?:[A-Z][A-Za-z0-9_]*\.)*[a-z][A-Za-z0-9_']*)`")

    for doc_rel in ("docs/REPORT.md", "README.md"):
        txt = (REPO_ROOT / doc_rel).read_text(encoding="utf-8")
        fqn_hits = fqn_re.findall(txt)
        assert len(fqn_hits) >= 5, f"Expected qualified Lean identifiers in {doc_rel}"
        for sym in fqn_hits:
            leaf = sym.split(".")[-1]
            if leaf == "lean" or not leaf[0].islower():
                continue
            assert sym in defined or leaf in defined, (
                f"Backticked Lean identifier `{sym}` in {doc_rel} not found under lean/SafetensorsCodeCert/"
            )
            if any(
                sym.startswith(pfx)
                for pfx in (
                    "SafetensorsCodeCert.Proofs.",
                    "SafetensorsCodeCert.BugInjection.",
                )
            ) and leaf not in {"concreteValidCheckpoint", "witnessM01", "witnessM02", "witnessM03", "witnessM04", "witnessM05", "m01CleanSafe", "m01BuggySafe", "m02CleanSafe", "m02BuggySafe", "m03CleanSafe", "m03BuggySafe", "m04CleanSafe", "m04BuggySafe", "m05CleanSafe", "m05BuggySafe", "liveClause", "liveMutantClauses", "safetensorsMutantSlot", "natSpanSum", "checkSpansDisjointBool"}:
                assert sym in audited or leaf in audited, (
                    f"Theorem `{sym}` in {doc_rel} not pinned in lean/VerifyAxioms.lean"
                )
        # Also verify every bare theorem name with known Lean proof prefixes exists verbatim
        for tok in thm_like_re.findall(txt):
            leaf = tok.split(".")[-1]
            if leaf.startswith(
                (
                    "safetensors_header_",
                    "safetensors_tensor_",
                    "safetensors_crown_",
                    "checkHeaderFraming",
                    "checkContiguousSpans",
                    "checkCheckedShapeProduct",
                    "checkTensorDtypeShape",
                    "checkUniqueNames",
                    "validateCheckpoint",
                    "all_five_mutants_",
                    "allGoldenVectors_",
                    "f4_divisibility_",
                    "f6_e2m3_divisibility_",
                    "alignHeaderLen",
                )
            ):
                assert leaf in defined, f"Lean identifier `{tok}` in {doc_rel} missing from lean/SafetensorsCodeCert/"


def test_verify_all_report_zero_gpu_and_deterministic() -> None:
    rep = json.loads((REPO_ROOT / "artifacts" / "verify_all_report.json").read_text(encoding="utf-8"))
    assert rep["ok"] is True
    assert rep["zero_gpu"]["ollama_size_vram"] == 0
    assert rep["zero_gpu"]["zero_gpu_ok"] is True
    assert "elapsed_sec" not in rep
    assert "duration_sec" not in rep


def test_zero_workstation_path_and_embargo_leaks_and_ux_budgets() -> None:
    # Negative self-test verifying JSON-escaped paths are caught by _HOST_LEAK_RE
    sample_json = json.dumps({"repo_root": "C:" + "\\" + "Anti" + "gravity" + "\\" + "x"})
    assert _HOST_LEAK_RE.search(sample_json) is not None

    skip = {".git", ".lake", "third_party", "target", "__pycache__", ".pytest_cache", ".ruff_cache", ".venv"}
    for root, dirs, files in os.walk(REPO_ROOT):
        dirs[:] = [d for d in dirs if d not in skip]
        for fname in files:
            p = Path(root) / fname
            if p.suffix.lower() not in {".md", ".json", ".yaml", ".yml", ".toml", ".cff", ".txt", ".py", ".rs", ".lean", ".svg", ".diff"}:
                continue
            raw = p.read_bytes()
            assert not raw.startswith(b"\xef\xbb\xbf"), f"BOM in {p}"
            assert b"\r\n" not in raw, f"CRLF in {p}"
            txt = raw.decode("utf-8")
            assert _HOST_LEAK_RE.search(txt) is None, f"Workstation path leak in {p.relative_to(REPO_ROOT)}"
            for slug in _CODECERT_SLUG_RE.findall(txt):
                assert slug in ALLOWED_PUBLIC_CODECERT_SLUGS, (
                    f"Non-allowlisted codecert slug `{slug}` in {p.relative_to(REPO_ROOT)}"
                )

    assert len((REPO_ROOT / "README.md").read_bytes()) <= 8192
    assert len((REPO_ROOT / "llms.txt").read_bytes()) <= 2560
    assert len((REPO_ROOT / "AGENTS.md").read_bytes()) <= 2048
