# MATH0 Door 32 T-count PR receipt

**29 December 2026**

- **PR:** https://github.com/Foundation-0/math0/pull/454 (OPEN; base `main`, head `feat/clifford-t-original-width-records`)
- **Commit:** `8b10b51657b721b230dede7f977078908f101d7e` — 101 files, +39,059 lines, every path under `studies/clifford-t-original-width/`
- **Branch pushed:** `origin/feat/clifford-t-original-width-records`

## R4 3/3 re-verification

Run with cwd inside `/tmp/math0-tcount-records/studies/clifford-t-original-width/`, `CUDA_VISIBLE_DEVICES=""`, Python 3.14.8:

| Mode | Command | Exit | Last line |
|---|---|---|---|
| Isolated | `python3 -I -B verify_tcount.py` | 0 | `ALL EXACT CHECKS PASS` |
| Optimized | `python3 -I -O -B verify_tcount.py` | 0 | `ALL EXACT CHECKS PASS` |
| Warnings as errors | `python3 -I -B -W error verify_tcount.py` | 0 | `ALL EXACT CHECKS PASS` |

- Receipt bodies byte-identical across all three modes AND byte-identical to the original source receipts; shared body SHA-256 `fe9a9d299d8ec290e91e903bc2427c885af62e576a9e009e4852e1bb73d7a435` (matches the value stated in REPORT.md).
- New receipt file SHA-256 (line 1 changed with the script rename): isolated `ef01d71a18e54de4be126d1bf8fcc6c6b842c9d40377b5c3bd61c33562a63a2d`, optimized `95fec55765f69267fc172ceea3a2c292d14da612aa33d4eb187cd092ec248db9`, warnings `d74a33853b0ed4541d5c55bb20597262c7685fcbf1d54d9ebb4fc4b246c01146`. The REPORT.md receipt table was updated to these values.
- 12/12 adversarial semantic mutations rejected (recorded in the receipt bodies).

**Environment note (deviation, documented):** `/tmp` is a tmpfs mounted with `usrquota`; the per-UID quota was saturated by concurrent sibling sessions, so writes inside the worktree failed with `EDQUOT` (even 1 KB probes). The three verification runs therefore executed with cwd inside the worktree (all inputs read from the worktree) while receipt stdout and `TMPDIR` were redirected to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tmp-tcount-r4/`. The five output/doc files that could not be written into the worktree (`README.md`, `REPORT.md`, `SHA256SUMS`, `receipts/isolated.txt`, `receipts/optimized.txt`) were assembled in a byte-verified staging copy on `/home` and committed through the worktree's git machinery with `GIT_WORK_TREE`/`GIT_INDEX_FILE` pointed at that staging copy. Controls performed: (1) no verifier code reads any of those five files (grep-verified; only comments mention README); (2) `diff -rq` confirmed the worktree and staging differed in exactly those five files, so every verifier-read input was byte-identical to the committed bytes; (3) `sha256sum --check SHA256SUMS` passes on the committed content; (4) the committed tree equals `origin/main` (`8e01b9f5`) plus exactly the 101 new files under `studies/clifford-t-original-width/` (verified via `git diff --name-status`).

## apros gate

`python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`:

- `README.md`: **0 failures, 0 warnings**
- PR body (staged file): **0 failures, 0 warnings**
- PR body (live, re-fetched via `gh pr view`): **0 failures, 0 warnings**; identical to the gated file except one trailing newline appended by `gh`

## Hygiene

- Zero matches for `Door 32`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `CLOUD-U*`, `EXP-Q*`, `/home/<user>` paths, usernames, or host identifiers across all 101 committed files (filenames, code comments, prose, README, PR body).
- Renames applied cleanly: `verify_door32_tcount.py` -> `verify_tcount.py`; `DOOR32_QUANTUM_TCOUNT_RECORDS_REPORT.md` -> `REPORT.md`; all references updated in `run_r4.sh`, `REPORT.md`, `PRIOR_ART.md`, `receipts/`, `SHA256SUMS`; `/tmp/door32-*` paths rewritten to `/tmp/tcount-*`.
- Zero em dashes (U+2014) and zero spaced en-dash / double-hyphen workarounds in all committed text files (table "absent" markers replaced with ASCII `-`).
- Excluded from the commit per instructions: `*.log`, `door32_verified.zip`, `__pycache__` (none present). All text/TSV/code/QASM/QC/JSON kept.

## Worktree cleanup

- `git worktree remove --force /tmp/math0-tcount-records` succeeded; directory confirmed gone.
- `git worktree list` no longer contains `/tmp/math0-tcount-records` (the three remaining entries belong to other sessions and were left untouched).
- Main checkout at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0` untouched and clean.

## Evidence locations

- Staging copy of the exact committed content and the fresh R4 receipts: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tmp-tcount-r4/` (`stage/repo/studies/clifford-t-original-width/`, `staged_receipts/`, `PR_BODY_staged.md`, `PR_BODY_live.md`, `README_staged.md`).
