# Security & Coordinated Disclosure Policy (`SafetensorsCodeCert`)

`SafetensorsCodeCert` is a defensive-only formal verification and mutant non-vacuity suite
targeting pinned `huggingface/safetensors v0.8.0` (`a406ca3e7a90598be0cd05a50069cb9bf5ef6ba6`,
`Apache-2.0`). Live defensive auditing (`scripts/audit_live_safetensors.py`) confirmed **0**
unpatched security defects on `v0.8.0` (`CLEAR_PUBLIC_PATCHED_UPSTREAM`,
`auto_embargo_latched = false`).

## Reporting Security Issues

- **Upstream `huggingface/safetensors` vulnerabilities:** Please report any suspected
  vulnerability in `safetensors` privately via Hugging Face's official GitHub Security
  Advisory channel at <https://github.com/huggingface/safetensors/security/advisories/new>.
- **Issues in `SafetensorsCodeCert` proofs, harness, or scripts:** Contact Jordan D. Endres
  at `jdendres93@gmail.com`.

## Automatic Embargo Latch

If `scripts/audit_live_safetensors.py` detects any missing upstream guard, pin mismatch,
or live parity discrepancy (`zero_day_embargo_triggered = true`), `scripts/emit_exports.py`
automatically latches `auto_embargo_latched = true`, writes a `0`-row embargo receipt to
`artifacts/hf_bug_injection_export.json`, and exits `rc = 2`. No crash/DoS exploit payloads
or uncoordinated disclosures are published for any unpatched upstream issue.
