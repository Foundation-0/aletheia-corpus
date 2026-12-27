# GeoCert-Q PR Ship Receipt

- PR URL: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/36
- PR number: 36
- Branch: study/geo-cert-q (base: main)
- Head SHA: 988e41b09cb8a2b61e3aeef62ad486d51a11149e
- Title: Add GeoCert-Q: exact rational geothermal fault-slip and output verifier

## CI checks (all pass, exit 0)

Workflow `geo-cert-q` ran on both push and pull_request events. All 7 matrix jobs green in each run:
checksum, verify-pinned, verify-unpinned, verify-optimized, verify-warnings-as-errors, mutation-tests, run-all.

## Local verification (pre-push)

- `sha256sum -c SHA256SUMS`: 12/12 OK
- `run_all.py`: exit 0, verdict ACCEPT 4/4, 1,676,401 checks, 281/281 pinned + 281/281 unpinned, three-mode byte parity
- apros gate `--dupes --strict` on README.md, FINDINGS.md, METHODS.md: 0/0 PASS
- Zero `__pycache__` / `.pyc` in repo

## Live PR body

- apros gate `--dupes --strict` on live body: 0/0 PASS
- Footer `Automated posting by agentic team with human oversight.` present exactly once
