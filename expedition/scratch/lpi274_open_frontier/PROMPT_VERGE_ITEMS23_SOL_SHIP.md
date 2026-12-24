You are finishing and verifying the stacked PR branch `feat/hash-cons-dag-and-library-interning` inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (based on `origin/fix/di1-gate-and-falsifiable-oracles`, PR #32 on `Foundation-0/verge`).

Prior engineering work already modified:
- `verge/ef_compression.py`
- `verge/lean_axiom_auditor.py`
- `verge/cli.py`
- `verge/subterm_factoring.py` (new)
- `tests/test_di1_and_oracles.py`
- `tests/test_verge_independent.py`
- `tests/test_library_interning.py` (new)

Your exact tasks:
1. Inspect `git status`, `git diff --stat`, and `.github/workflows/` to see the exact CI commands used in `Foundation-0/verge`.
2. Run ALL existing and new tests in all 3 R4 parity modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, plus whatever pytest/unittest command CI uses; keep `PYTHONDONTWRITEBYTECODE=1`). Check that:
   - Zero bare `assert`s outside `tests/` (or follow repo convention; verify `-I -O -B` passes 100%).
   - Hash-cons `ProofDAG`, bit-cost model, library-wide Lean interner with recursive nested `MData` stripping, shared-closure ratio, and closed-subterm greedy factoring engine (`verge/subterm_factoring.py`) all work cleanly and deterministically with zero skipped or weakened checks.
   - If any minor bug, warning under `-W error`, or test failure appears, fix it cleanly at the root cause without weakening any falsifiable oracle or invariant.
3. Read `README.md` (and `docs/PREREGISTRATION.md` if relevant) and update `README.md` concisely so it accurately documents the new hash-consed `ProofDAG`, exact bit-cost accounting, library-wide Lean interning, and closed-subterm factoring capabilities.
4. Load and strictly follow `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` for ALL prose (`README.md` edits and PR body):
   - ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`).
   - ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`), ZERO model/vendor/CLI names, ZERO host paths (`[REDACTED_SECRET:unix_home_path]`).
   - Clear, grounded, honest scope accounting (distinguish verified exact invariants from heuristic greedy factoring).
5. Write `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` containing the complete GitHub PR description targeting base branch `fix/di1-gate-and-falsifiable-oracles` (PR #32).
6. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes` on BOTH `README.md` AND `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` and confirm `0 FAIL / 0 WARN` (`0` em/en dashes, `0` internal IDs, `0` host paths).
7. Confirm zero `__pycache__`, `.pytest_cache`, or stray temporary files remain in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt`.
8. Stage all intended files and make ONE clean local commit on `feat/hash-cons-dag-and-library-interning` using:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Do NOT run `git push` or `gh pr create` (handled separately).
9. Write a compact `<=25`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/VERGE_ITEMS23_FINISH_RECEIPT.md` listing: commit SHA, exact files changed, test counts & exit codes across all 3 R4 modes, `apros` gate result on `README.md` and PR body, and any caveats.
