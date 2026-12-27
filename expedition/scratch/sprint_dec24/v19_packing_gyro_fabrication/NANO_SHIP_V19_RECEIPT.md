# NANO_SHIP_V19_RECEIPT

- PR: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/59 (#59)
- Branch: `studies/packing-gyro-fabrication` (base `main`)
- Commit: `ffc7077829af8433042261d8e872d13f27366bb3`
- Path: `studies/packing-gyro-fabrication/` (35 files: 34 checksummed + `SHA256SUMS`)
- `sha256sum -c SHA256SUMS`: 34/34 OK; `SHA256SUMS` byte-identical to source (`cmp` clean)
- Hygiene: 0 `.html`, 0 `.lake/`, 0 `__pycache__/`, 0 `.pyc`, 0 `/home/` paths, 0 em-dashes (U+2014), 0 internal tracking IDs
- Pre-commit apros gate (`README.md`, `FINDINGS.md`, `PACKING_GYRO_FABRICATION_REPORT.md`, `--dupes --strict`): 0 failures, 0 warnings each
- PR body gate (staged `pr_body.md`, `--dupes --strict`): 0 failures, 0 warnings; footer present exactly once
- Live read-back (`gh pr view 59 --json body`, `--dupes --strict`): 0 failures, 0 warnings; footer exactly once; body identical to staged (trailing newline only)
- CI checks: `verify` pass (run 52142066888, job 161233099474, 7s)
- Cleanup: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v19` removed (`chmod -R u+w` then `rm -rf`), confirmed absent
- Source deliverable untouched; no `pkill`/`killall`/`leanchecker --help` run
