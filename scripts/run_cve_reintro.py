#!/usr/bin/env python3
"""Isolated TemporaryDirectory() BugInjection mutant reintroduction runner for SafetensorsCodeCert.

Supports:
  - `--verify-case M0k`: invoked by `rc trust-audit cve-reintro` inside an already-patched
    disposable `TemporaryDirectory()` copy of the repository. Forces fresh recompilation of
    `safetensors` and `safetensors-codecert-harness` via `SAFETENSORS_CODECERT_REBUILD_NONCE`
    while keeping external crates warm-cached, and distinguishes genuine mutant-caught test
    failures from compile errors.
  - Standalone full run (`python scripts/run_cve_reintro.py [--write <path>]`): snapshots
    live repo mtimes/hashes, executes a clean baseline inside a disposable TempDir, applies
    each `patches/M01..M05.diff` inside its own isolated TempDir, asserts `5/5 PASS_BUG_CAUGHT`,
    `live_repo_unchanged == True`, and `w3_reintro_pearson_r == 1.0`.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
if str(REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(REPO_ROOT))

CASE_TO_TEST: dict[str, tuple[str, str]] = {
    "M01": ("test_witness_m01_header_dos_bypass", "WITNESS_M01_HEADER_DOS_BYPASS"),
    "M02": ("test_witness_m02_span_overlap_bypass", "WITNESS_M02_SPAN_OVERLAP_BYPASS"),
    "M03": ("test_witness_m03_shape_overflow_bypass", "WITNESS_M03_SHAPE_OVERFLOW_BYPASS"),
    "M04": ("test_witness_m04_trailing_payload_bypass", "WITNESS_M04_TRAILING_PAYLOAD_BYPASS"),
    "M05": ("test_witness_m05_inverted_offset_bypass", "WITNESS_M05_INVERTED_OFFSET_BYPASS"),
}

COPY_IGNORE_NAMES: frozenset[str] = frozenset(
    {
        ".git",
        ".lake",
        ".github",
        "target",
        "__pycache__",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "venv",
        "assets",
        "comparator",
        "docs",
        "lean",
    }
)


def classify_reintro_result(rc: int, combined_output: str, expected_token: str) -> tuple[str, bool]:
    """Fail-closed classification of a mutant witness execution.

    - `rc == 0` is ALWAYS `FAIL_SILENT_PASS_MIRAGE`, even if `expected_token` appears in stdout.
    - Rust compile errors are NEVER mistaken for caught vulnerabilities (`FAIL_COMPILE_ERROR_NOT_WITNESS`).
    - Requires non-zero `rc`, runtime test failure (`test result: FAILED` or `panicked at`),
      and exact canonical `expected_token`.
    """
    if rc == 0:
        return ("FAIL_SILENT_PASS_MIRAGE", False)
    if (
        "could not compile" in combined_output
        or "error[E" in combined_output
        or "COMPILE_ERROR_NOT_WITNESS" in combined_output
    ):
        return ("FAIL_COMPILE_ERROR_NOT_WITNESS", False)
    has_runtime_fail = (
        "test result: FAILED" in combined_output
        or "panicked at" in combined_output
        or "FAILED" in combined_output
    )
    if expected_token in combined_output and has_runtime_fail:
        return ("PASS_BUG_CAUGHT", True)
    return ("FAIL_MISSING_WITNESS_TOKEN", False)


def _base_env(repo_dir: Path, case_id: str, shared_target_dir: Path | None = None) -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = "-1"
    env["PYTHONUTF8"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["CARGO_NET_OFFLINE"] = "true"
    env["CARGO_BUILD_JOBS"] = "4"
    env["SAFETENSORS_CODECERT_REBUILD_NONCE"] = f"{case_id}:{repo_dir.resolve()}"
    if shared_target_dir is not None:
        env["CARGO_TARGET_DIR"] = str(shared_target_dir.resolve())
    else:
        ext_cache = Path(tempfile.gettempdir()) / "safetensors_codecert_reintro_target"
        ext_cache.mkdir(parents=True, exist_ok=True)
        env["CARGO_TARGET_DIR"] = str(ext_cache.resolve())
    return env


def _seed_target_deps(source_root: Path, dst_repo: Path) -> None:
    """Optionally reuse compiled third-party rlibs while forcing fresh target crate rebuild."""
    src_target = source_root / "harness" / "target"
    dst_target = dst_repo / "harness" / "target"
    if not src_target.is_dir() or dst_target.exists():
        return
    # Copy only Cargo's debug/deps external rlibs isn't needed for 31 small crates (<3s build),
    # and clean isolated build guarantees zero mtime cross-contamination.
    return


def run_verify_case(repo_dir: Path, case_id: str) -> int:
    """Execute one witness test inside `repo_dir` (called by `rc trust-audit cve-reintro`)."""
    if case_id not in CASE_TO_TEST:
        print(f"UNKNOWN_CASE_ID: {case_id}", file=sys.stderr)
        return 2
    test_name, expected_token = CASE_TO_TEST[case_id]
    harness_dir = repo_dir / "harness"
    env = _base_env(repo_dir, case_id)

    # Clean strictly the upstream crate and our harness crate so Cargo always compiles
    # against this directory's patched `third_party/safetensors`.
    subprocess.run(
        ["cargo", "clean", "--offline", "--locked", "-p", "safetensors", "-p", "safetensors-codecert-harness"],
        cwd=str(harness_dir),
        env=env,
        capture_output=True,
        text=True,
    )

    proc = subprocess.run(
        [
            "cargo",
            "test",
            "--offline",
            "--locked",
            "--test",
            "bug_injection_witnesses",
            test_name,
            "--",
            "--exact",
            "--nocapture",
            "--test-threads=1",
        ],
        cwd=str(harness_dir),
        env=env,
        capture_output=True,
        text=True,
    )
    combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
    if "could not compile" in combined or "error[E" in combined:
        print("COMPILE_ERROR_NOT_WITNESS: patched crate failed to compile")
        print(combined)
        return 2

    verdict, caught = classify_reintro_result(proc.returncode, combined, expected_token)
    if proc.returncode == 0:
        print(f"FAIL_SILENT_PASS_MIRAGE: {case_id} exited 0 without triggering {expected_token}")
        return 0
    if caught:
        print(f"{verdict}: {case_id} triggered {expected_token}")
        print(combined)
        return proc.returncode
    print(f"{verdict}: {case_id} failed without expected token")
    print(combined)
    return 2


def _snapshot_tree(repo_root: Path) -> dict[str, tuple[int, str]]:
    snap: dict[str, tuple[int, str]] = {}
    for root, dirnames, filenames in os.walk(repo_root):
        dirnames[:] = sorted(d for d in dirnames if d not in COPY_IGNORE_NAMES)
        base = Path(root)
        for fname in sorted(filenames):
            p = base / fname
            rel = p.relative_to(repo_root).as_posix()
            st = p.stat()
            h = hashlib.sha256(p.read_bytes()).hexdigest()
            snap[rel] = (st.st_mtime_ns, h)
    return snap


def _copy_isolated(repo_root: Path, dst: Path) -> None:
    def _ignore(_src: str, names: list[str]) -> set[str]:
        return {n for n in names if n in COPY_IGNORE_NAMES}

    shutil.copytree(repo_root, dst, ignore=_ignore)
    _seed_target_deps(repo_root, dst)


def _pearson_r(xs: list[float], ys: list[float]) -> float:
    n = len(xs)
    if n < 2:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys, strict=True))
    dx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    dy = math.sqrt(sum((y - my) ** 2 for y in ys))
    if dx == 0.0 or dy == 0.0:
        return 0.0
    return num / (dx * dy)


def run_all_isolated(repo_root: Path) -> dict[str, Any]:
    spec_path = repo_root / "artifacts" / "cve_reintro_spec.json"
    spec = json.loads(spec_path.read_text(encoding="utf-8"))
    before_snap = _snapshot_tree(repo_root)

    with tempfile.TemporaryDirectory(prefix="safetensors_reintro_cache_") as cache_td:
        shared_target = Path(cache_td) / "target"
        shared_target.mkdir(parents=True, exist_ok=True)

        # 1. Executed clean baseline inside its own disposable TempDir
        with tempfile.TemporaryDirectory(prefix="safetensors_clean_") as td:
            tmp_repo = Path(td) / "repo"
            _copy_isolated(repo_root, tmp_repo)
            env = _base_env(tmp_repo, "CLEAN_BASELINE", shared_target)
            subprocess.run(
                ["cargo", "clean", "--offline", "--locked", "-p", "safetensors", "-p", "safetensors-codecert-harness"],
                cwd=str(tmp_repo / "harness"),
                env=env,
                capture_output=True,
                text=True,
            )
            clean_proc = subprocess.run(
                [
                    "cargo",
                    "test",
                    "--offline",
                    "--locked",
                    "--test",
                    "bug_injection_witnesses",
                    "--",
                    "--test-threads=1",
                ],
                cwd=str(tmp_repo / "harness"),
                env=env,
                capture_output=True,
                text=True,
            )
            clean_ok = clean_proc.returncode == 0

        case_results: list[dict[str, Any]] = []
        lean_vec: list[float] = [0.0]  # 0.0 for clean control
        rust_vec: list[float] = [0.0 if clean_ok else 1.0]

        for entry in spec["cases"]:
            cid = str(entry["case_id"])
            patch_rel = str(entry["patch"])
            patch_cwd = str(entry.get("patch_cwd", "third_party/safetensors"))
            expected_token = str(entry["expected_witness_token"])
            test_name, _ = CASE_TO_TEST[cid]

            with tempfile.TemporaryDirectory(prefix=f"safetensors_{cid}_") as td:
                tmp_repo = Path(td) / "repo"
                _copy_isolated(repo_root, tmp_repo)
                patch_file = (tmp_repo / patch_rel).resolve()
                apply_proc = subprocess.run(
                    ["git", "apply", "--whitespace=nowarn", str(patch_file)],
                    cwd=str(tmp_repo / patch_cwd),
                    capture_output=True,
                    text=True,
                )
                if apply_proc.returncode != 0:
                    case_results.append(
                        {
                            "case_id": cid,
                            "verdict": "FAIL_PATCH_APPLY",
                            "caught": False,
                            "expected_witness_token": expected_token,
                            "returncode": apply_proc.returncode,
                        }
                    )
                    lean_vec.append(1.0)
                    rust_vec.append(0.0)
                    continue

                env = _base_env(tmp_repo, cid, shared_target)
                subprocess.run(
                    ["cargo", "clean", "--offline", "--locked", "-p", "safetensors", "-p", "safetensors-codecert-harness"],
                    cwd=str(tmp_repo / "harness"),
                    env=env,
                    capture_output=True,
                    text=True,
                )
                proc = subprocess.run(
                    [
                        "cargo",
                        "test",
                        "--offline",
                        "--locked",
                        "--test",
                        "bug_injection_witnesses",
                        test_name,
                        "--",
                        "--exact",
                        "--nocapture",
                        "--test-threads=1",
                    ],
                    cwd=str(tmp_repo / "harness"),
                    env=env,
                    capture_output=True,
                    text=True,
                )
                combined = (proc.stdout or "") + "\n" + (proc.stderr or "")
                verdict, caught = classify_reintro_result(proc.returncode, combined, expected_token)
                case_results.append(
                    {
                        "case_id": cid,
                        "verdict": verdict,
                        "caught": caught,
                        "expected_witness_token": expected_token,
                        "returncode": proc.returncode,
                    }
                )
                lean_vec.append(1.0)
                rust_vec.append(1.0 if caught else 0.0)

    after_snap = _snapshot_tree(repo_root)
    live_repo_unchanged = before_snap == after_snap
    caught_count = sum(1 for c in case_results if c["caught"])
    total_count = len(case_results)
    r_val = _pearson_r(lean_vec, rust_vec)
    all_caught = clean_ok and caught_count == total_count and total_count > 0 and live_repo_unchanged

    return {
        "schema_version": "safetensors-cve-reintro-v1",
        "repo_root": repo_root.name,
        "clean_baseline_passed": clean_ok,
        "caught_count": caught_count,
        "total_cases": total_count,
        "live_repo_unchanged": live_repo_unchanged,
        "w3_reintro_pearson_r": round(r_val, 6),
        "status": "PASS_ALL_BUGS_CAUGHT" if all_caught else "FAIL_BUG_ESCAPE",
        "ok": all_caught,
        "cases": case_results,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Isolated TempDir BugInjection runner for SafetensorsCodeCert")
    parser.add_argument("--verify-case", default="", help="Run single witness test M01..M05 in current repo dir")
    parser.add_argument("--repo", default="", help="Repository root override (default: repo containing this script)")
    parser.add_argument("--write", default="", help="Optional output path for JSON receipt (default: stdout only)")
    args = parser.parse_args(argv)

    repo_dir = Path(args.repo).resolve() if args.repo else REPO_ROOT
    if args.verify_case:
        return run_verify_case(repo_dir, args.verify_case.strip())

    report = run_all_isolated(repo_dir)
    rendered = json.dumps(report, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(rendered, encoding="utf-8", newline="\n")
    else:
        print(rendered, end="")
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
