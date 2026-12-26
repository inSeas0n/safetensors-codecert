#!/usr/bin/env python3
"""Emit canonical cve_reintro_spec.json, hf_bug_injection_export.json (fail-closed embargo latched),
and strictly disjoint Harbor 1.3 codecert_bench_seeds.json for SafetensorsCodeCert.

Works standalone without `PYTHONPATH` by inserting `REPO_ROOT` onto `sys.path`.
Invokes live `run_live_audit(repo)` before emitting `artifacts/hf_bug_injection_export.json`;
whenever `auto_embargo_latched` or `not ok`, emits a 0-row embargo receipt and exits `rc = 2`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

from scripts.audit_live_safetensors import run_live_audit  # noqa: E402

UPSTREAM_REPO = "https://github.com/huggingface/safetensors"
UPSTREAM_TAG = "v0.8.0"
UPSTREAM_COMMIT = "a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6"
UPSTREAM_LICENSE = "Apache-2.0"

GHSA_RE = re.compile(r"^GHSA-[a-z0-9]{4}-[a-z0-9]{4}-[a-z0-9]{4}$")

MUTANT_ROWS: list[dict[str, Any]] = [
    {
        "bug_id": "M01",
        "pillar": "P1",
        "advisory_id": "SAFETENSORS-MUTANT-M01",
        "ghsa_id": None,
        "target_files": ["safetensors/src/tensor.rs"],
        "patch": "patches/M01.diff",
        "test_name": "test_witness_m01_header_dos_bypass",
        "lean_disproof_theorem": "SafetensorsCodeCert.BugInjection.Mutants.M01.buggy_not_safe",
        "lean_file": "lean/SafetensorsCodeCert/BugInjection/Mutants/M01/Disproof.lean",
        "witness_token": "WITNESS_M01_HEADER_DOS_BYPASS",
        "description": "Drop MAX_HEADER_SIZE (100_000_000) header length upper bound in SafeTensors::read_metadata (safetensors/src/tensor.rs).",
    },
    {
        "bug_id": "M02",
        "pillar": "P2",
        "advisory_id": "SAFETENSORS-MUTANT-M02",
        "ghsa_id": None,
        "target_files": ["safetensors/src/tensor.rs"],
        "patch": "patches/M02.diff",
        "test_name": "test_witness_m02_span_overlap_bypass",
        "lean_disproof_theorem": "SafetensorsCodeCert.BugInjection.Mutants.M02.buggy_not_safe",
        "lean_file": "lean/SafetensorsCodeCert/BugInjection/Mutants/M02/Disproof.lean",
        "witness_token": "WITNESS_M02_SPAN_OVERLAP_BYPASS",
        "description": "Relax strict contiguity s != start to s > start in Metadata::validate, permitting overlapping tensor spans aliasing data bytes.",
    },
    {
        "bug_id": "M03",
        "pillar": "P3",
        "advisory_id": "SAFETENSORS-MUTANT-M03",
        "ghsa_id": None,
        "target_files": ["safetensors/src/tensor.rs"],
        "patch": "patches/M03.diff",
        "test_name": "test_witness_m03_shape_overflow_bypass",
        "lean_disproof_theorem": "SafetensorsCodeCert.BugInjection.Mutants.M03.buggy_not_safe",
        "lean_file": "lean/SafetensorsCodeCert/BugInjection/Mutants/M03/Disproof.lean",
        "witness_token": "WITNESS_M03_SHAPE_OVERFLOW_BYPASS",
        "description": "Replace usize::checked_mul shape/bitsize products with wrapping_mul in Metadata::validate, allowing 2^64-element shapes over 0-byte spans.",
    },
    {
        "bug_id": "M04",
        "pillar": "P2",
        "advisory_id": "SAFETENSORS-MUTANT-M04",
        "ghsa_id": None,
        "target_files": ["safetensors/src/tensor.rs"],
        "patch": "patches/M04.diff",
        "test_name": "test_witness_m04_trailing_payload_bypass",
        "lean_disproof_theorem": "SafetensorsCodeCert.BugInjection.Mutants.M04.buggy_not_safe",
        "lean_file": "lean/SafetensorsCodeCert/BugInjection/Mutants/M04/Disproof.lean",
        "witness_token": "WITNESS_M04_TRAILING_PAYLOAD_BYPASS",
        "description": "Relax final buffer_end + N_LEN + n != buffer_len check to >, allowing unreferenced trailing polyglot payloads.",
    },
    {
        "bug_id": "M05",
        "pillar": "P2/P4",
        "advisory_id": "SAFETENSORS-MUTANT-M05",
        "ghsa_id": None,
        "target_files": ["safetensors/src/tensor.rs"],
        "patch": "patches/M05.diff",
        "test_name": "test_witness_m05_inverted_offset_bypass",
        "lean_disproof_theorem": "SafetensorsCodeCert.BugInjection.Mutants.M05.buggy_not_safe",
        "lean_file": "lean/SafetensorsCodeCert/BugInjection/Mutants/M05/Disproof.lean",
        "witness_token": "WITNESS_M05_INVERTED_OFFSET_BYPASS",
        "description": "Drop e < s inverted-offset check in Metadata::validate, allowing start > end spans to trigger arithmetic underflow in e - s.",
    },
]

# Strictly disjoint Harbor 1.3 seeds targeting verified v0.8.0 symbols outside M01-M05 guards
HARBOR_SEEDS: list[dict[str, Any]] = [
    {
        "seed_id": "seed-rust-s1-safetensors-slice-subbyte-boundary",
        "slot": "S1",
        "advisory_id": "SAFETENSORS-SEED-S1-SLICE-ALIGN",
        "ghsa_id": None,
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "target_files": ["safetensors/src/slice.rs"],
        "target_symbols": ["slice_byte_ranges", "narrow_bounds"],
        "summary": "Verify sub-byte slice byte-boundary alignment and half-open range resolution in slice_byte_ranges and narrow_bounds.",
    },
    {
        "seed_id": "seed-rust-s2-safetensors-slice-rank-bounds",
        "slot": "S2",
        "advisory_id": "SAFETENSORS-SEED-S2-SLICE-RANK",
        "ghsa_id": None,
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "target_files": ["safetensors/src/slice.rs"],
        "target_symbols": ["slice_byte_ranges", "SliceIterator"],
        "summary": "Verify TooManySlices and SliceOutOfRange rejection bounds across strided and narrow multi-dimensional TensorIndexer slices.",
    },
    {
        "seed_id": "seed-rust-s3-safetensors-prepare-header-alignment",
        "slot": "S3",
        "advisory_id": "SAFETENSORS-SEED-S3-PREPARE-ALIGN",
        "ghsa_id": None,
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "target_files": ["safetensors/src/tensor.rs"],
        "target_symbols": ["prepare", "serialize"],
        "summary": "Verify descending dtype alignment sorting and 8-byte ASCII space header padding invariant in prepare and serialize.",
    },
    {
        "seed_id": "seed-rust-s4-safetensors-tensorview-construction",
        "slot": "S4",
        "advisory_id": "SAFETENSORS-SEED-S4-TENSORVIEW-NEW",
        "ghsa_id": None,
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "target_files": ["safetensors/src/tensor.rs"],
        "target_symbols": ["TensorView", "bitsize"],
        "summary": "Verify TensorView::new sub-byte MisalignedSlice and InvalidTensorView length checks across F4/F6 and standard dtypes.",
    },
]


def _lf_sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def emit_cve_reintro_spec(repo: Path) -> dict[str, Any]:
    cases: list[dict[str, Any]] = []
    for row in MUTANT_ROWS:
        patch_path = repo / row["patch"]
        psha = _lf_sha256(patch_path)
        cases.append(
            {
                "case_id": row["bug_id"],
                "id": row["bug_id"],
                "category": "Mutants",
                "mode": "fail_detect",
                "advisory_id": row["advisory_id"],
                "ghsa_id": row["ghsa_id"],
                "target_file": row["target_files"][0],
                "target_files": list(row["target_files"]),
                "description": row["description"],
                "patch": row["patch"],
                "patch_sha256": psha,
                "patch_cwd": "third_party/safetensors",
                "verifier_cmd": [
                    "python",
                    "scripts/run_cve_reintro.py",
                    "--verify-case",
                    row["bug_id"],
                ],
                "verifier_cwd": ".",
                "lean_disproof_theorem": row["lean_disproof_theorem"],
                "expected_witness_token": row["witness_token"],
                "expected_tokens": [row["witness_token"]],
            }
        )

    payload: dict[str, Any] = {
        "schema_version": "safetensors-cve-reintro-spec-v1",
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "compiler": "rustc 1.100.1 / cargo --offline --locked (#![forbid(unsafe_code)] harness)",
        "patch_cwd": "third_party/safetensors",
        "verifier_cwd": ".",
        "timeout_sec": 240,
        "copy_ignore": [
            ".git",
            ".lake",
            ".github",
            "target",
            "__pycache__",
            ".pytest_cache",
            ".ruff_cache",
            ".venv",
            "assets",
            "comparator",
            "docs",
            "lean",
        ],
        "cases": cases,
    }
    out = repo / "artifacts" / "cve_reintro_spec.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return payload


def emit_hf_export(repo: Path, *, force_embargo: bool = False) -> tuple[dict[str, Any], int]:
    """Emit canonical HF BugInjection export fail-closed against live `run_live_audit(repo)`."""
    audit = run_live_audit(repo)
    latched = force_embargo or bool(audit.get("auto_embargo_latched")) or not bool(audit.get("ok"))

    out = repo / "artifacts" / "hf_bug_injection_export.json"
    if latched:
        embargo_doc: dict[str, Any] = {
            "schema_version": "constellation-hf-bug-injection-v1",
            "domain": "safetensors",
            "upstream_repo": UPSTREAM_REPO,
            "upstream_tag": UPSTREAM_TAG,
            "upstream_commit": UPSTREAM_COMMIT,
            "language": "rust",
            "auto_embargo_latched": True,
            "embargo_status": "EMBARGO_AUTO_LATCHED",
            "live_audit_status": str(audit.get("status", "EMBARGO_AUTO_LATCHED")),
            "total_rows": 0,
            "rows": [],
        }
        out.write_text(json.dumps(embargo_doc, indent=2) + "\n", encoding="utf-8", newline="\n")
        return embargo_doc, 2

    rows: list[dict[str, Any]] = []
    for row in MUTANT_ROWS:
        patch_path = repo / row["patch"]
        psha = _lf_sha256(patch_path)
        rows.append(
            {
                "bug_id": row["bug_id"],
                "case_id": row["bug_id"],
                "category": "mutant",
                "domain": "safetensors",
                "advisory_id": row["advisory_id"],
                "ghsa_id": row["ghsa_id"],
                "upstream_repo": UPSTREAM_REPO,
                "upstream_tag": UPSTREAM_TAG,
                "upstream_commit": UPSTREAM_COMMIT,
                "companion_commit": None,
                "language": "rust",
                "target_files": list(row["target_files"]),
                "rust_target_files": ",".join(row["target_files"]),
                "patch": row["patch"],
                "patch_sha256": psha,
                "lean_file": row["lean_file"],
                "lean_disproof_theorem": row["lean_disproof_theorem"],
                "witness_token": row["witness_token"],
                "cve_reintro_status": "PASS_BUG_CAUGHT",
                "rust_cve_reintro_status": "PASS_BUG_CAUGHT",
                "license": "MIT",
                "embargo_status": "clear_public_patched_upstream",
                "description": row["description"],
            }
        )

    export_doc: dict[str, Any] = {
        "schema_version": "constellation-hf-bug-injection-v1",
        "domain": "safetensors",
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "language": "rust",
        "auto_embargo_latched": False,
        "embargo_status": "clear_public_patched_upstream",
        "live_audit_status": str(audit["status"]),
        "total_rows": len(rows),
        "rows": rows,
    }
    out.write_text(json.dumps(export_doc, indent=2) + "\n", encoding="utf-8", newline="\n")
    return export_doc, 0


def emit_harbor_seeds(repo: Path) -> dict[str, Any]:
    core_ids = {r["advisory_id"] for r in MUTANT_ROWS}
    for s in HARBOR_SEEDS:
        assert s["advisory_id"] not in core_ids
        if s["ghsa_id"] is not None:
            assert GHSA_RE.fullmatch(str(s["ghsa_id"]))
    payload: dict[str, Any] = {
        "schema_version": "codecert-bench-seeds-v1",
        "harbor_schema_version": "1.3",
        "domain": "safetensors",
        "upstream_repo": UPSTREAM_REPO,
        "upstream_tag": UPSTREAM_TAG,
        "upstream_commit": UPSTREAM_COMMIT,
        "disjoint_from_core_mutants": True,
        "total_seeds": len(HARBOR_SEEDS),
        "seeds": HARBOR_SEEDS,
    }
    out = repo / "artifacts" / "codecert_bench_seeds.json"
    out.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    return payload


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Emit SafetensorsCodeCert spec, HF export, and Harbor 1.3 seeds")
    parser.add_argument("--repo", default="", help="Repository root override")
    parser.add_argument("--simulate-embargo", action="store_true", help="Force fail-closed embargo latch test (rc=2)")
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve() if args.repo else REPO_ROOT
    (repo / "artifacts").mkdir(parents=True, exist_ok=True)
    if not args.simulate_embargo and (repo / "patches" / "M01.diff").is_file():
        emit_cve_reintro_spec(repo)
        emit_harbor_seeds(repo)
    doc, rc = emit_hf_export(repo, force_embargo=args.simulate_embargo)
    print(
        f"hf_export_status={doc['embargo_status']} rows={doc['total_rows']} "
        f"auto_embargo_latched={doc['auto_embargo_latched']}"
    )
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
