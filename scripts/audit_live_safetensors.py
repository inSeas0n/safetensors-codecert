#!/usr/bin/env python3
"""Defensive-only live upstream audit for pinned `huggingface/safetensors v0.8.0`.

Verifies:
1. Read-only `third_party/safetensors` checkout exists and matches 100% of LF-normalized
   SHA-256 locks in `artifacts/upstream_pin.json` (`files` and `file_sha256`).
2. Comment-stripped presence of all 5 security guards in `safetensors/src/tensor.rs`
   (`M01` `MAX_HEADER_SIZE`, `M02` `s != start`, `M03` `usize::checked_mul`,
   `M04` `buffer_end + N_LEN + n != buffer_len`, `M05` `e < s`).
3. Parity & mutant-reintro receipt consistency when present on disk.

Fails closed with `auto_embargo_latched = True` on any missing checkout, pin mismatch,
missing upstream guard, or parity embargo trigger. Read-only stdout by default (`--write ""`).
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


def strip_rust_comments(text: str) -> str:
    """Strip Rust `//` and nested `/* ... */` comments while preserving string/raw-string/char literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_line = False
    in_str = False
    raw_hashes: int | None = None
    char_re = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u\{[0-9a-fA-F_]{1,6}\}|[^\n\r])|[^'\\\n\r])'")
    raw_start_re = re.compile(r'b?r(#*)"')

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            i += 1
            continue
        if block_depth > 0:
            if ch == "/" and nxt == "*":
                block_depth += 1
                i += 2
                continue
            if ch == "*" and nxt == "/":
                block_depth -= 1
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if raw_hashes is not None:
            close_seq = '"' + ("#" * raw_hashes)
            if text.startswith(close_seq, i):
                out.append(close_seq)
                i += len(close_seq)
                raw_hashes = None
            else:
                out.append(ch)
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append(text[i : i + 2])
                i += 2
                continue
            out.append(ch)
            if ch == '"':
                in_str = False
            i += 1
            continue

        if ch == "/" and nxt == "/":
            in_line = True
            i += 2
            continue
        if ch == "/" and nxt == "*":
            block_depth = 1
            i += 2
            continue
        if ch in ("r", "b") and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            rm = raw_start_re.match(text, i)
            if rm is not None:
                raw_hashes = len(rm.group(1))
                out.append(rm.group(0))
                i = rm.end()
                continue
        if ch == "'":
            cm = char_re.match(text, i)
            if cm is not None:
                out.append(cm.group(0))
                i = cm.end()
                continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


SURFACE_CHECKS: tuple[tuple[str, str, re.Pattern[str]], ...] = (
    (
        "M01_max_header_size_cap",
        "safetensors/src/tensor.rs",
        re.compile(r"if\s+n\s*>\s*MAX_HEADER_SIZE\s*\{\s*return\s+Err\s*\(\s*SafeTensorError::HeaderTooLarge\s*\)", re.DOTALL),
    ),
    (
        "M02_strict_contiguity_guard",
        "safetensors/src/tensor.rs",
        re.compile(r"if\s+s\s*!=\s*start\s*\|\|\s*e\s*<\s*s\s*\{"),
    ),
    (
        "M03_checked_mul_shape_and_bits",
        "safetensors/src/tensor.rs",
        re.compile(r"try_fold\s*\(\s*1usize\s*,\s*usize::checked_mul\s*\).*?\.checked_mul\s*\(\s*info\.dtype\.bitsize\s*\(\s*\)\s*\)", re.DOTALL),
    ),
    (
        "M04_exact_buffer_end_coverage",
        "safetensors/src/tensor.rs",
        re.compile(r"if\s+buffer_end\s*\+\s*N_LEN\s*\+\s*n\s*!=\s*buffer_len\s*\{\s*return\s+Err\s*\(\s*SafeTensorError::MetadataIncompleteBuffer\s*\)", re.DOTALL),
    ),
    (
        "M05_inverted_offset_guard",
        "safetensors/src/tensor.rs",
        re.compile(r"if\s+s\s*!=\s*start\s*\|\|\s*e\s*<\s*s\s*\{"),
    ),
    (
        "P3_subbyte_align_and_span_size",
        "safetensors/src/tensor.rs",
        re.compile(r"if\s+nbits\s*%\s*8\s*!=\s*0\s*\{\s*return\s+Err\s*\(\s*SafeTensorError::MisalignedSlice\s*\).*?if\s+e\s*-\s*s\s*!=\s*size", re.DOTALL),
    ),
)


def run_live_audit(repo_root: Path) -> dict[str, Any]:
    """Run defensive read-only upstream audit on pinned `third_party/safetensors`."""
    repo = Path(repo_root).resolve()
    pin_path = repo / "artifacts" / "upstream_pin.json"
    up_root = repo / "third_party" / "safetensors"

    if not pin_path.is_file():
        return {
            "schema_version": "safetensors-live-audit-v1",
            "repo_root": repo.name,
            "ok": False,
            "status": "EMBARGO_MISSING_UPSTREAM_PIN",
            "auto_embargo_latched": True,
            "pin_verified": False,
            "ghsa_patched_verified": False,
            "unpatched_defects_found": len(SURFACE_CHECKS),
            "checks_passed": 0,
            "checks_total": len(SURFACE_CHECKS),
            "checks": [],
        }

    pin = json.loads(pin_path.read_text(encoding="utf-8"))
    if not up_root.is_dir():
        return {
            "schema_version": "safetensors-live-audit-v1",
            "repo_root": repo.name,
            "upstream_repo": pin.get("upstream_repo", ""),
            "upstream_tag": pin.get("upstream_tag", ""),
            "upstream_commit": pin.get("upstream_commit", ""),
            "ok": False,
            "status": "EMBARGO_MISSING_UPSTREAM_CHECKOUT",
            "auto_embargo_latched": True,
            "pin_verified": False,
            "ghsa_patched_verified": False,
            "unpatched_defects_found": len(SURFACE_CHECKS),
            "checks_passed": 0,
            "checks_total": len(SURFACE_CHECKS),
            "checks": [],
        }

    # 1. Verify 100% LF SHA-256 pin completeness across both `files` and `file_sha256`
    pin_mismatches: list[str] = []
    pinned_map = dict(pin.get("file_sha256", {}))
    files_entries = list(pin.get("files", []))
    entry_paths = {str(item["path"]) for item in files_entries}
    if set(pinned_map.keys()) != entry_paths or not pinned_map:
        pin_mismatches.append("upstream_pin.json files/file_sha256 key mismatch")

    for rel, expected_sha in sorted(pinned_map.items()):
        fp = up_root / rel
        if not fp.is_file():
            pin_mismatches.append(f"missing:{rel}")
            continue
        actual_sha = hashlib.sha256(fp.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
        if actual_sha != expected_sha:
            pin_mismatches.append(f"sha_mismatch:{rel}")

    pin_verified = len(pin_mismatches) == 0

    # 2. Verify all 5 comment-stripped upstream guards
    stripped_cache: dict[str, str] = {}
    check_rows: list[dict[str, Any]] = []
    for check_id, rel, pat in SURFACE_CHECKS:
        if rel not in pinned_map:
            check_rows.append({"check_id": check_id, "file": rel, "passed": False, "reason": "file_not_pinned"})
            continue
        if rel not in stripped_cache:
            fp = up_root / rel
            stripped_cache[rel] = strip_rust_comments(fp.read_text(encoding="utf-8")) if fp.is_file() else ""
        matched = bool(pat.search(stripped_cache[rel]))
        check_rows.append({"check_id": check_id, "file": rel, "passed": matched})

    checks_passed = sum(1 for row in check_rows if row["passed"])
    checks_total = len(SURFACE_CHECKS)
    unpatched_defects_found = checks_total - checks_passed

    # 3. Cross-check parity receipt & cve-reintro receipt fail-closed when present
    parity_ok = True
    parity_path = repo / "artifacts" / "rust_parity_receipt.json"
    if parity_path.is_file():
        pdoc = json.loads(parity_path.read_text(encoding="utf-8"))
        if pdoc.get("zero_day_embargo_triggered") or int(pdoc.get("mismatches", 1)) != 0 or pdoc.get("status") != "PASS_EXACT_PARITY":
            parity_ok = False

    reintro_verified = True
    reintro_path = repo / "artifacts" / "rc_cve_reintro_receipt.json"
    if reintro_path.is_file():
        rdoc = json.loads(reintro_path.read_text(encoding="utf-8"))
        cases = rdoc.get("cases", [])
        if not cases or not all(c.get("verdict") == "PASS_BUG_CAUGHT" for c in cases) or not rdoc.get("live_repo_unchanged"):
            reintro_verified = False

    auto_embargo_latched = (
        unpatched_defects_found > 0 or not pin_verified or not parity_ok or not reintro_verified
    )
    ok = not auto_embargo_latched and checks_passed == checks_total and checks_total > 0

    return {
        "schema_version": "safetensors-live-audit-v1",
        "repo_root": repo.name,
        "upstream_repo": pin["upstream_repo"],
        "upstream_tag": pin["upstream_tag"],
        "upstream_commit": pin["upstream_commit"],
        "license": pin.get("license", "Apache-2.0"),
        "ok": ok,
        "status": "CLEAR_PUBLIC_PATCHED_UPSTREAM" if ok else "EMBARGO_AUTO_LATCHED",
        "auto_embargo_latched": auto_embargo_latched,
        "pin_verified": pin_verified,
        "pin_mismatches": pin_mismatches,
        "parity_verified": parity_ok,
        "ghsa_patched_verified": ok and reintro_verified,
        "unpatched_defects_found": unpatched_defects_found,
        "checks_passed": checks_passed,
        "checks_total": checks_total,
        "checks": check_rows,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Read-only defensive live upstream audit for safetensors v0.8.0")
    parser.add_argument("--repo", default="", help="Repository root override")
    parser.add_argument("--write", default="", help="Optional output path (default: stdout only)")
    args = parser.parse_args(argv)

    repo = Path(args.repo).resolve() if args.repo else REPO_ROOT
    report = run_live_audit(repo)
    rendered = json.dumps(report, indent=2) + "\n"
    if args.write:
        Path(args.write).write_text(rendered, encoding="utf-8", newline="\n")
    else:
        print(rendered, end="")
    return 0 if report["ok"] else 2


if __name__ == "__main__":
    raise SystemExit(main())
