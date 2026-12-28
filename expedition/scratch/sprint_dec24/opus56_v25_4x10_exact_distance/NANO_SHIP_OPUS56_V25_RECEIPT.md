# NANO SHIP RECEIPT: OPUS56 v25 4x10 non-cofactor obstruction

## PR

- URL: https://github.com/Foundation-0/math0/pull/425
- Branch: `feat/pair-deleted-4x10-noncofactor-obstruction` -> `main`
- Commit: `6e629ce3b35be6631641e1d7f7c68f784ba53f7f`
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers
- Subdirectory: `studies/pair-deleted-4x10-noncofactor-obstruction/` (30 files = 29 hashed + SHA256SUMS)
- lean-toolchain: `leanprover/lean4:v4.37.1`; no new `.github/workflows/*.yml`

## Gate results (PR copy)

- `sha256sum -c SHA256SUMS`: 29/29 OK (also re-verified after regeneration runs, no drift)
- AST scan `py/build_codes.py`, `py/certify.py`: 0 bare asserts
- Interpreter parity: both scripts exit 0 under `-I -B`, `-I -O -B`, `-I -B -W error`
- `g++ -std=c++17 -O3 -Wall -Wextra -Werror cpp/isd.cpp`: clean, 0 warnings (binary deleted after test)
- `verify_apros_gate.py README.md --dupes --strict`: 0 failures, 0 warnings
- Hygiene grep (case-insensitive) across all 30 files for `/home/`, v22/v23/v25, opus56, local4/local5, cloud, lpi-, sop-, exp-q, sprint_dec, co-authored-by, model/vendor/CLI names: 0 matches

## Archive verification

- `git archive HEAD studies/pair-deleted-4x10-noncofactor-obstruction` extracted to fresh dir: `sha256sum -c SHA256SUMS` = 29/29 OK
- ZERO binaries / `.lake` / `.pyc` / `__pycache__` (only `reproduce.sh` executable, as in source)

## PR body apros gate

- Draft `/tmp/pr98_body.md`: 0 failures, 0 warnings
- Live body fetched via `gh pr view 425 --json body`: 0 failures, 0 warnings
- Footer `> Automated posting by agentic team with human oversight.` present exactly once

## Final CI checks (all green)

| Check | Result | Duration |
|---|---|---|
| Analyze (actions) | pass | 41s |
| Analyze (python) | pass | 1m24s |
| CodeQL | pass | 1s |

`gh pr checks 425` exit 0. PR state: OPEN.

## Cleanup

Removed: `/tmp/math0_pr98_noncofactor`, `/tmp/pr98_archive_check`, `/tmp/pr98_body.md`, `/tmp/pr98_live.md` (plus temp logs).
