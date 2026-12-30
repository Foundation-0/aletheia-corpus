# I3 Stacked PR Receipt

## Pull request

- URL: https://github.com/Foundation-0/aletheia/pull/176
- PR number: 176 (state: OPEN)
- Base branch: `feat/claims-lock-and-planted-faults` (stacked on PR #171)
- Head branch: `feat/i3-satisfiable-hypothesis-witness-guard`
- Head commit: `0dfc1cc9445fb32d843266478467434fd8d12ad6` (verified as PR headRefOid)
- Title: "Enforce macro-closed I3 satisfiable-hypothesis witness checks in claims lock"
- Commit author: `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By` lines in the commit message.

## Diff scope and hygiene (ebd17eb..0dfc1cc)

Exactly 6 files changed, +2705/-35:

- `aletheia/audit_check.py`
- `aletheia/claims_lock.py`
- `aletheia/cli.py`
- `aletheia/hypothesis_witness.py`
- `tests/test_claims_lock_r5.py`
- `tests/test_hypothesis_witness_i3.py`

Hygiene scan of the full diff: 0 host paths (`/home/`), 0 secrets, 0 internal identifiers (`LPI-`, `SOP-`, `EXP-`, `CS-`, `KG-`, `AUDIT-`, `Track S`). A broad secret-pattern grep returned 57 hits, all manually inspected and confirmed false positives (Lean `Token`/`tokens` parsing identifiers in `claims_lock.py`).

## R4 3/3 pure-Python parity

Environment: `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=.`. System `python3` has no pytest, so the project venv interpreter `$HOME/.venvs/aletheia-gpu/bin/python3` (pytest 9.2.0) was used. All runs in `ship_work_i3_stacked/` at commit `0dfc1cc`:

1. `python3 -I -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py` → 67 passed, 11 skipped, 336 subtests passed (1.92s)
2. `python3 -I -O -B -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py` → 67 passed, 11 skipped, 336 subtests passed (1.86s)
3. `python3 -I -B -W error -m pytest -q tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py` → 67 passed, 11 skipped, 336 subtests passed (1.86s)

Result: 3/3 pass, identical counts across all three flag combinations.

## PR body prose gate

`python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict i3_stacked_pr_body.md` → PASS, 0 failures, 0 warnings (exit 0). The live PR body was re-fetched with `gh pr view 176 --json body` and re-gated: PASS, 0/0. Live body matches the staged file byte-for-byte except a trailing newline stripped by GitHub.

## Read-only verification of publish/aletheia-s168-velocity-engine

Only `git status -s` and `sha256sum` were run there; this job made no writes to that clone. Observed state: the clone carries pre-existing modifications and untracked files from other workstreams (15 modified, 8 untracked paths). Of the 6 I3 files, `aletheia/hypothesis_witness.py` and `tests/test_hypothesis_witness_i3.py` hash-match commit `0dfc1cc`; `aletheia/audit_check.py`, `aletheia/claims_lock.py`, `aletheia/cli.py` and `tests/test_claims_lock_r5.py` differ from the commit, i.e. the publish clone does not carry the final stacked state. No changes were made there during this job.

## Cleanup

- `ship_work_i3_stacked/` deleted (confirmed absent from directory listing).
- `pub_head26f3c71/` deleted (confirmed absent from directory listing).
- `/home` usage after cleanup: 920G/952G (98%).

# VERDICT: I3_STACKED_PR_SHIPPED_CLEANLY
