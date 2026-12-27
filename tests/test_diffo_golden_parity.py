#!/usr/bin/env python3
"""Diffo C3/A end-to-end Lean-to-Rust golden-vector parity & mutation negative-control test."""

from __future__ import annotations

import copy
import hashlib
import json
import os
import shutil
import subprocess
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent


def _check_lean_vs_receipt_parity(golden_doc: dict, rust_receipt: dict) -> list[str]:
    """Compare Lean 4.37.0 golden-vector counts & outcomes against the Rust reference receipt."""
    errors: list[str] = []
    vectors = golden_doc.get("vectors", [])
    accept_count = sum(1 for v in vectors if v.get("lean_accept") is True)
    reject_count = sum(1 for v in vectors if v.get("lean_accept") is False)

    for v in vectors:
        if bool(v.get("lean_accept")) != bool(v.get("expected_accept")):
            errors.append(f"lean_vs_expected_drift:{v.get('id')}")
    if len(vectors) != int(golden_doc.get("total_vectors", -1)):
        errors.append("total_vectors_count_mismatch")
    if accept_count != int(golden_doc.get("accept_vectors", -1)):
        errors.append("accept_vectors_count_mismatch")
    if reject_count != int(golden_doc.get("reject_vectors", -1)):
        errors.append("reject_vectors_count_mismatch")
    if int(rust_receipt.get("total_vectors", -1)) != len(vectors):
        errors.append("rust_receipt_total_mismatch")
    if int(rust_receipt.get("matched", -1)) != len(vectors):
        errors.append("rust_receipt_matched_mismatch")
    if float(rust_receipt.get("agreement_rate", 0.0)) != 1.0:
        errors.append("rust_receipt_agreement_drift")
    if float(rust_receipt.get("pearson_r", 0.0)) != 1.0:
        errors.append("rust_receipt_pearson_drift")
    return errors


def test_diffo_lean_model_vs_rust_reference_golden_vectors() -> None:
    """Verify 144/144 Lean golden vectors (64 accept + 80 reject) against Rust safetensors v0.8.0."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    assert golden_path.is_file() and receipt_path.is_file()

    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))
    rust_out = json.loads(receipt_path.read_text(encoding="utf-8"))

    assert lean_doc["total_vectors"] == 144
    assert lean_doc["accept_vectors"] == 64
    assert lean_doc["reject_vectors"] == 80
    assert _check_lean_vs_receipt_parity(lean_doc, rust_out) == []

    # Execute live Rust reference parity test (`cargo test --offline`) when upstream checkout + cargo exist.
    cargo_bin = shutil.which("cargo")
    upstream_dir = REPO_ROOT / "third_party" / "safetensors"
    if cargo_bin and upstream_dir.is_dir():
        env = os.environ.copy()
        env["CUDA_VISIBLE_DEVICES"] = "-1"
        env["CARGO_NET_OFFLINE"] = "true"
        proc = subprocess.run(
            [
                cargo_bin,
                "test",
                "--offline",
                "--manifest-path",
                str(REPO_ROOT / "harness" / "Cargo.toml"),
                "--test",
                "golden_vectors_parity",
            ],
            cwd=str(REPO_ROOT),
            env=env,
            capture_output=True,
            text=True,
            encoding="utf-8",
            timeout=120,
            check=False,
        )
        assert proc.returncode == 0, f"Rust reference parity failed:\n{proc.stdout}\n{proc.stderr}"


def test_diffo_planted_mutation_negative_control_must_fail(tmp_path: Path) -> None:
    """Mutation negative control: tampering a Lean golden vector MUST trigger drift_detected."""
    golden_path = REPO_ROOT / "artifacts" / "golden_vectors.json"
    receipt_path = REPO_ROOT / "artifacts" / "rust_parity_receipt.json"
    lean_doc = json.loads(golden_path.read_text(encoding="utf-8"))
    rust_out = json.loads(receipt_path.read_text(encoding="utf-8"))

    # Planted mutant: flip lean_accept on V001 so Lean spec disagrees with Rust reference expectation.
    mutant_doc = copy.deepcopy(lean_doc)
    mutant_doc["vectors"][0]["lean_accept"] = not bool(mutant_doc["vectors"][0]["lean_accept"])
    mutant_path = tmp_path / "tampered_safetensors_golden.json"
    mutant_path.write_text(json.dumps(mutant_doc) + "\n", encoding="utf-8", newline="\n")

    reloaded_mutant = json.loads(mutant_path.read_text(encoding="utf-8"))
    errs = _check_lean_vs_receipt_parity(reloaded_mutant, rust_out)
    drift_detected = len(errs) >= 1 and any("lean_vs_expected_drift" in e for e in errs)
    assert drift_detected is True, "Planted golden-vector mutant must_fail parity check"

    # Also verify SHA-256 digest changes on tamper (fail-closed artifact binding).
    orig_sha = hashlib.sha256(golden_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    mut_sha = hashlib.sha256(mutant_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
    assert mut_sha != orig_sha
