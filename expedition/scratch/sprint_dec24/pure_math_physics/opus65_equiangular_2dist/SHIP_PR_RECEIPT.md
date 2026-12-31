# SHIP PR RECEIPT — Equiangular Lines 1/7 Non-Attainment Study

Date: 2026-12-30. Source: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus65_equiangular_2dist` (OPUS-65C sealed).

## Published artifacts

- PR: https://github.com/Foundation-0/math0/pull/524
  - Branch: `study/equiangular-lines-1-7-nonattainment` (base `main`)
  - Title: "Add study: equiangular lines with common angle 1/7 and infinite non-attainment"
- Commit SHA: `a32c8bca46ae37adb867d3b08b4fea55a7463ca1` (7 files, all under `studies/equiangular-lines-1-7-nonattainment/`)
- #54 comment: https://github.com/Foundation-0/math0/issues/54#issuecomment-8243370492
- Staged files: `MANUSCRIPT.md`, `README.md`, `verify_equiangular.py`, `mutate_equiangular.py`, `run_r4.py`, `R4_RECEIPT.json`, `SHA256SUMS.txt`
- NOT copied (internal only): `OPUS65_EQUIANGULAR_2DIST_REPORT.md`, all BRIEF_*/AUDIT_*/REAUDIT_* files, all `.log` files.

## Source integrity (pre-staging, in source dir)

- `sha256sum -c SHA256SUMS.txt`: RC=0, all 6 entries OK.
- `python3 -I -B run_r4.py --check`: RC=0, `R4 PASS modes=3 stdout=b869a4dc7a623b40 json=a9c1d46dbce36e8b receipt=current`.
- `python3 -I -B verify_equiangular.py`: `VERDICT PASS (29 checks)`.
- `python3 -I -B mutate_equiangular.py`: `mutants=153 killed=153 survivors=0 misattributed=0`.

## SEALED-list handling (staged copy only)

`SHA256SUMS.txt` listed the internal report `OPUS65_EQUIANGULAR_2DIST_REPORT.md`. In the staged copy only, that entry was replaced by `README.md`; `run_r4.py` itself references neither the report nor `SHA256SUMS.txt`, so no code change was needed. `python3 -I -B run_r4.py --write` regenerated `R4_RECEIPT.json` byte-identical to the source receipt (diff empty; same stdout/json digests), confirming the three `.py` sources are untouched. `SHA256SUMS.txt` was regenerated over the 6 public files; all hashes except the swapped line match the source values exactly (MANUSCRIPT `5463c732...`, verify `624e56b8...`, mutate `0f1a7adc...`, run_r4 `e0a27fae...`, receipt `ec97fbda...`; README `d1c9c923...`). All 29 checks, 153 mutants, 15 CLI probes and exact arithmetic untouched.

Staged verification before commit: `sha256sum -c` RC=0 (6/6 OK), `run_r4.py --check` RC=0 (R4 PASS modes=3, receipt=current), verify `VERDICT PASS (29 checks)`, mutate `153/153 killed`.

## Apros gate (`verify_apros_gate.py --dupes --strict`), staged

- `README.md`: PASS, `summary: 0 failure(s), 0 warning(s)`
- PR body file: PASS, `summary: 0 failure(s), 0 warning(s)`
- #54 comment file: PASS, `summary: 0 failure(s), 0 warning(s)`

## Apros gate, re-fetched live from GitHub

- Live PR body (`gh pr view 524 --json body --jq .body`): PASS, `0 failure(s), 0 warning(s)`; content identical to staged (only a fetch trailing-newline artifact).
- Live #54 comment (`gh issue view 54`, last comment, author `ahrazzle`): PASS, `0 failure(s), 0 warning(s)`; identical to staged.
- Live `README.md` (via contents API on the branch): byte-identical to staged (`README_LIVE_BYTE_IDENTICAL`), PASS `0/0`.
- Both live texts end with the exact footer line `Posted via an automated research workflow on behalf of ahrazzle.`

## Leak scan

Pattern (as specified, case-sensitive): `OPUS|opus|claude|anthropic|codex|astra|gemini|mistral|vibe|[REDACTED_SECRET:unix_home_path]|aletheia|LPI-|EXP-|SOP-|KG-|CS-|AUDIT-|REAUDIT`

- ALL staged files (7): NONE (grep RC=1).
- PR body (staged + live): NONE.
- #54 comment (staged + live): NONE.
- Live README: NONE.
- Zero `__pycache__` / `*.pyc` in staged tree; zero `WEIGHTS` occurrences; zero em/en dashes (U+2014/U+2013) in `README.md`, PR body, #54 comment (staged and live); zero `@`-mentions.
- Known false positive under a case-INsensitive sweep: the sealed mutant label `exp-bound` in `mutate_equiangular.py:59` (a descriptive name for a mutation that shrinks an exponential search bound, not an internal ID). The file is sealed byte-identical (hash `0f1a7adc...` matches source and `R4_RECEIPT.json`) and the brief forbids touching the mutants, so it was left as is. The specified pattern is case-sensitive (`OPUS|opus` both enumerated; ID prefixes uppercase) and does not match it.
- Note: `MANUSCRIPT.md` is the sealed scientific document, copied byte-identical; it carries its own typography (unspaced en dashes in numeric ranges and compound names, one spaced en dash in a Remark 6.2 table cell, paragraphs over 420 chars). The 0/0 gate requirement was applied to the three drafted texts (README, PR body, #54 comment) per the brief's step 5; the manuscript was not modified.

## Fresh-clone verification (branch clone at HEAD `a32c8bca46ae37adb867d3b08b4fea55a7463ca1`)

Inside `studies/equiangular-lines-1-7-nonattainment/`:

- `sha256sum -c SHA256SUMS.txt`: RC=0, 6/6 OK (MANUSCRIPT.md, README.md, verify_equiangular.py, mutate_equiangular.py, run_r4.py, R4_RECEIPT.json).
- `python3 -I -B run_r4.py --check`: RC=0, `R4 PASS modes=3 stdout=b869a4dc7a623b40 json=a9c1d46dbce36e8b receipt=current` (3x R4 byte-identical, 15/15 exit-2 probes).
- `python3 -I -B verify_equiangular.py`: `VERDICT PASS (29 checks)` (29/29).
- `python3 -I -B mutate_equiangular.py`: `mutants=153 killed=153 survivors=0 misattributed=0` (153/153).

## Cleanup

Deleted `$HOME/.cache/pr_stage/math0_equiangular_1_7`, `$HOME/.cache/pr_stage/math0_equiangular_1_7_verify` and all `/tmp` drafts (PR body, comment, live fetches). Verified absent. `STAGING_DELETED_OK`.
