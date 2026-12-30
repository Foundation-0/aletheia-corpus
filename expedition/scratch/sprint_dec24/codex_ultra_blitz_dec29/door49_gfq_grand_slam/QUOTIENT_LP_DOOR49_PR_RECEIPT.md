# PR Receipt: GF(2) 129-256, GF(7), GF(8), GF(9) Grand Slam

## PR

- URL: https://github.com/Foundation-0/quotient-lp-bounds/pull/37
- Branch: `feat/gf2-gf7-gf8-gf9-grand-slam-bounds` (base `main`)
- Commit: `e090aea59863a11f268cb9ca8196e973db43486c`
- Study directory: `studies/gf2-gf7-gf8-gf9-grand-slam/`
- Files: 69 (68 listed in SHA256SUMS plus SHA256SUMS itself)
- Size: 31 MB total (largest single file: `certificates/gf8.jsonl.gz` at 8.6 MB, well under GitHub limits)

## R4 3-Mode Verification

All three interpreter modes exit 0 with byte-identical stdout, matching `verification/r4.txt`:

| Mode | Exit | Byte-identical |
|---|---|---|
| `python3 -I -B verify_grand_slam_duals.py` | 0 | yes |
| `python3 -I -O -B verify_grand_slam_duals.py` | 0 | yes |
| `python3 -I -B -W error verify_grand_slam_duals.py` | 0 | yes |

Output confirms: 10,637 strict reductions, 28,045 dimension steps, 97 equalities, 27/27 adversarial mutations rejected.

## check.sh

`sh verification/check.sh` exits 0. Confirms:
- R4 3/3 byte-identical across all modes
- All auxiliary audits pass (small, split, split_examples, fibers, baer, plane_audit, build, compare, literature)
- `audit/headlines.py` passes (97 exact rows, 10 headline witnesses, 8 split proofs in report)
- `sha256sum -c SHA256SUMS` reports 68/68 OK

## sha256sum

`sha256sum -c SHA256SUMS` exits 0 with 68/68 files OK (100%).

## apros Gate

`verify_apros_gate.py --dupes --strict` exits 0 with 0 failures and 0 warnings on:

| Target | Result |
|---|---|
| PR title (staged) | PASS 0/0 |
| PR body (staged) | PASS 0/0 |
| `README.md` | PASS 0/0 |
| `REPORT.md` | PASS 0/0 |
| PR title (live re-fetched) | PASS 0/0 |
| PR body (live re-fetched) | PASS 0/0 |

## Renames and Scrubs Applied

- `DOOR49_GRAND_SLAM_REPORT.md` -> `REPORT.md`
- `verify_door49_grand_slam_duals.py` -> `verify_grand_slam_duals.py`
- Added clean `README.md`
- Scrubbed all occurrences of Door 49, Door 44, Door 39, SOP-27, door49-env, and old filenames across markdown files and script headers
- References to earlier studies now use PR #33 and PR #35
- Updated filename references in `verification/check.sh`, `audit/BAER.md`, `audit/sweep.py`, `audit/headlines.py`
- Regenerated `SHA256SUMS` cleanly

## Staging Cleanup

Staging clone at `$HOME/.cache/pr_stage/quotient-lp-door49` deleted after live verification confirmed.
