# PR Receipt: Exact FMM Wave 2 certificates to Foundation-0/math0

**PR:** https://github.com/Foundation-0/math0/pull/461 (OPEN)
**Branch:** `feat/exact-fmm-wave2-202-certs` (base `main`)
**Commit:** `0cce963f65b41d65faa7fc2a8423fb40bb5a428e`
**Title:** Add 202 exact rectangular matrix multiplication certificates over F2, Z, ternary and Q

## Staged content

- Directory: `studies/exact-fmm-wave2/` (entire diff; no Lean library files changed)
- Files: 285 (per `PR_FILES.txt`), total size 20,055,340 bytes (20 MB)
- Renames applied for public cleanliness: `DOOR46_FMM_WAVE2_REPORT.md` -> `REPORT.md`,
  `verify_door46_fmm_wave2.py` -> `verify_fmm_wave2.py`, `data/door35.csv` ->
  `data/pr457_baseline.csv`, `data/door35-bounds.csv` -> `data/pr457_bounds.csv`,
  `frontier_a/door35-f2.json.gz` -> `frontier_a/pr457_f2.json.gz`
- Internal IDs scrubbed (Door 46, Door 35, door35, D35, SOP-, LPI-, CS-[0-9],
  Track S, KG-, [REDACTED_SECRET:unix_home_path], model/vendor/CLI names): zero occurrences remain
  in `README.md`, `REPORT.md`, `PR_STAGING.md`, `PR_BODY.md` and all script headers
- Excluded from staging: handoff tarball + digest, runner logs, `__pycache__`,
  `.pyc`, any file over 15 MB (`find . -size +15M` empty in the staged clone)

## Verification (run inside the final staged clone)

- `python3 -I -B verify_fmm_wave2.py`, `python3 -I -O -B verify_fmm_wave2.py`,
  `python3 -I -B -W error verify_fmm_wave2.py`: all exit 0 with byte-identical
  stdout and stderr. Result: PASS, 202 rank files (F2 114, Q 53, T 33, Z 2),
  2,324,310,351 rank tensor entries, 2 controls with 45,000 entries, 24/24
  mutations rejected.
- `sh run_r4.sh`: exit 0, refreshed `results/r4.txt` with "R4 3/3 identical
  stdout and stderr"; regenerated `results/verification.csv` is byte-identical
  to the source copy.
- `sha256sum -c SHA256SUMS`: exit 0, 284/284 files OK (manifest regenerated
  over the renamed file list after the R4 refresh).
- Bonus: `python3 -I -B -W error check_blocks.py | cmp - results/blocks.csv` matches.
- `replay.sh` (full offline reconstruction with C11 builds) was not re-run in
  the staging clone; all scripts referencing renamed files were updated
  consistently (`comparison.py`, `score.py`, `frontier_a/project.py`,
  `check_blocks.py`, `run_r4.sh`, READMEs).

## Prose gate (apros)

`python3 -I -B $HOME/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`
exit 0 with **0 failures, 0 warnings** on each of:

- PR title (staged file and live re-fetched title)
- PR body (staged `PR_BODY.md` and live re-fetched body via
  `gh pr view 461 --json title,body`; live text matches the staged files
  byte-for-byte)
- `README.md`
- `REPORT.md`

Fixes required to reach 0/0 on `REPORT.md`: 768 spaced en-dash table
placeholders replaced with ASCII hyphens, `SOP-9`/`SOP-27` headers renamed,
30 over-420-character paragraphs split at sentence boundaries, internal IDs
and old file names replaced with PR 457 references.

## Cleanup

- Staging clone `$HOME/.cache/pr_stage/math0-door46` deleted after live
  verification; confirmed absent.
- PR body ends with the required automated-posting disclosure line.
