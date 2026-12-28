# NANO SHIP RECEIPT: OPUS56_V32 (WittCarryBorderRank) -> Foundation-0/math0

- **PR:** #431 (Draft, OPEN)
- **URL:** https://github.com/Foundation-0/math0/pull/431
- **Branch:** `feat/witt-carry-vs-border-rank` (from `origin/main`, shallow clone)
- **Commit:** `935b3e4d394e044925f4d637652d4b44304ef961`
- **Author = Committer:** shahid arifuddin <shahid@askaconsult.com>
- **Co-Authored-By trailers:** 0
- **Destination:** `studies/witt-carry-vs-border-rank/` (15 files staged = 14 in SHA256SUMS + SHA256SUMS itself; `git ls-files` matched exactly)

## Integrity

- Study-local `.gitignore` set to `lean/.lake/`, `.lake/`, `__pycache__/`, `*.pyc` (adjusted from source; SHA256SUMS regenerated after).
- No `.lake/`, `__pycache__/`, `*.pyc`, or binaries in the copied tree.
- `SHA256SUMS`: 14 entries, `sha256sum -c` 14/14 OK, exit 0.
- SHA256SUMS file hash: `6d04ff3ca9a27a50cd1f60184c09f517f6bacf050485a5e876abbb8b524a6505`

## Local pre-push checks (PYTHONDONTWRITEBYTECODE=1, CUDA_VISIBLE_DEVICES="")

- `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `src/verify.py`: all exit 0, byte-identical stdout, empty stderr, `ALL CHECKS PASSED`.
- AST scan of all `.py`: 0 bare `assert`.
- Hygiene grep: 0 internal IDs (OPUS56/V32/V31/V29/V28/V26/LPI-/SOP-/AUDIT-/EXP-Q/KG-/CS-/#45xx), 0 `/home/` paths, 0 secrets, 0 model/agent/vendor names.
- `verify_apros_gate.py studies/witt-carry-vs-border-rank/README.md --dupes --strict`: 0 failures, 0 warnings.

## PR body apros gate

- Pre-post `/tmp/pr109_body.md --dupes --strict`: 0/0 PASS (after splitting list items into separate paragraphs to clear A8 length warnings).
- Live read-back `gh pr view 431 --json body` -> `/tmp/pr109_live.md --dupes --strict`: 0/0 PASS; body identical to staged file except GitHub's trailing newline; automated-posting blockquote present once.

## CI + CodeQL (all GREEN)

| Check | Status | Conclusion | Duration |
|---|---|---|---|
| Analyze (actions) | completed | success | 42s |
| Analyze (python) | completed | success | 1m19s |
| CodeQL | completed | success | 2s |

Actions run: 52216660167. No pending checks remain.

## Cleanup

- Deleted `/tmp/ship_math0_pr109`, `/tmp/pr109_body.md`, `/tmp/pr109_live.md` (and temporary check outputs).

Status: SHIPPED_100PCT_GREEN
