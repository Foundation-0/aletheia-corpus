# NANO_SHIP_GPU_STRIKE1_RECEIPT

## PR
- URL: https://github.com/Moissanite-Labs/weft-loom/pull/85
- Commit: abdc1f4e89f3e8d269af841aef958c3a7ddc4dfd
- Branch: feat/rtx3080-inference-arch-spheremap-v4-study
- Base: main

## Gate-1 hygiene scrubs applied (in PR copy only)
- `run.sh:6-7`: replaced absolute `[REDACTED_SECRET:unix_home_path]/...` paths with `PYTHON_BIN`/`GUARD_CMD` env vars (defaults: `python3`, empty)
- `README.md:12` + all `$P` refs: replaced `$HOME/.venvs/aletheia-gpu/bin/python3` with `python3`
- `runtime.py:49`: `ALETHEIA_RESOURCE_GUARD_ACTIVE` -> `RESOURCE_GUARD_ACTIVE`
- `verify.py`: extended leak check to all text files; regex built from `chr()` codes so no literal forbidden token appears
- `weights.py`: already clean (uses `Path.home()`, public HF model IDs)

## Verification results
- Source baseline: `sha256sum -c SHA256SUMS` = 38/38 OK (before and after)
- CPU verification: `verify.py` (3 modes), `fixtures.py`, `summarize.py` all exit 0
- `summary.json` identical before/after summarize.py
- Recomputed SHA256SUMS: 38/38 OK
- `git archive HEAD:... | tar -x` + `sha256sum -c`: 38/38 OK
- Hygiene grep (case-insensitive, 13 patterns): 0 matches
- `verify_apros_gate.py` README.md: 0 failures, 0 warnings
- `verify_apros_gate.py` RESULTS.md: 0 failures, 0 warnings
- `verify_apros_gate.py` /tmp/pr93_body.md: 0 failures, 0 warnings
- `verify_apros_gate.py` live PR body: 0 failures, 0 warnings
- `check_index.py`: exit 0 (37 records, 18 notes indexed)

## CI status
All 8 checks GREEN:
- Analyze (actions), Analyze (c-cpp), Analyze (javascript-typescript), Analyze (python): pass
- audit-ledger-tooling: pass
- indexes: pass
- siliconcordat-cut-bundle: pass
- CodeQL: pass

## Teardown
- Clone removed: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr93_weft_loom_rtx3080_study`
- Temp files removed: `/tmp/pr93_*`
- Source deliverable untouched: 38/38 OK
