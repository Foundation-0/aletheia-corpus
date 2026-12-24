# PR Strike 4 Finisher (Pass 2): Finalize, Verify, Push & Open Foundation-0/verge PR

You are finishing an ALREADY-BUILT git worktree at `/tmp/verge-pr-adapters` for `Foundation-0/verge`.
All 7 files are ALREADY in place:
- `docs/meta-search.md` (modified)
- `docs/copositivity-and-fibre-pricing.md` (new)
- `verge/copositivity.py` (new)
- `verge/fibre_pricing.py` (new)
- `tests/test_copositivity_adapter.py` (new)
- `tests/test_fibre_pricing.py` (new)
- `tests/bench_fibre_pricing.py` (new)

**CRITICAL:** There is an untracked `lean/.lake` directory — do NOT `git add .` or stage `lean/.lake`! Only stage the 7 files listed above.

## Exact Steps (Be Fast & Focused — Budget 300s)
1. Check `git -C /tmp/verge-pr-adapters branch --show-current` and `git -C /tmp/verge-pr-adapters log -n 2 --oneline`. Confirm base branch on `origin`: check if `feat/regime-gated-meta-search` still exists as an open PR (`gh pr list -R Foundation-0/verge --state open`) or was merged into `main`. Target `--base feat/regime-gated-meta-search` if open, else `--base main`.
2. Verify all 3 new test/bench files (`tests/test_copositivity_adapter.py`, `tests/test_fibre_pricing.py`, `tests/bench_fibre_pricing.py`) and existing `tests/test_verge_independent.py` run cleanly under all 3 strict R4 modes (`-B`, `-O -B`, `-B -W error`, using `-I` where imports allow or `PYTHONPATH=/tmp/verge-pr-adapters python3 -B` — ensure bit-identical stdout across the 3 modes for each deterministic test/verifier!). Note: if `bench_fibre_pricing.py` has a very long runtime, verify its exact default runtime first with `timeout 45` so you don't burn the turn budget.
3. Verify zero bare `assert` statements in all 5 new `.py` files (`verge/copositivity.py`, `verge/fibre_pricing.py`, `tests/test_copositivity_adapter.py`, `tests/test_fibre_pricing.py`, `tests/bench_fibre_pricing.py`).
4. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/audit_hygiene.py` on the 7 files (must report `ok=True`: 0 em/en dashes, 0 host paths, 0 internal tracking IDs like `LPI-*`/`SOP-*`/`Cluster *`/`Track S*`/`KG-*`, 0 private repo names, 0 `__pycache__`). Fix any hygiene hit before committing. Also ensure `apros`-clean direct prose in the docs and PR body (no em/en dashes, no buzzwords, honest scope including the retention ablation where `top-k` beat diversity retention).
5. Clean up `/tmp/r4out` and any `__pycache__` in `/tmp/verge-pr-adapters`.
6. Stage ONLY the 7 files explicitly (`git add docs/meta-search.md docs/copositivity-and-fibre-pricing.md verge/copositivity.py verge/fibre_pricing.py tests/test_copositivity_adapter.py tests/test_fibre_pricing.py tests/bench_fibre_pricing.py`), commit cleanly, and push the branch to `origin`.
7. Open the PR on `Foundation-0/verge` via `gh pr create` with a crisp, honest, `apros`-clean title and body (zero em/en dashes, zero internal IDs, zero host paths).
8. Remove the temporary worktree `/tmp/verge-pr-adapters` cleanly (`git -C <main_verge_clone> worktree remove --force /tmp/verge-pr-adapters` after confirming `lean/.lake` is the only untracked leftover, or remove `lean/.lake` first and `git worktree remove`). Confirm `/tmp/verge-pr-adapters` no longer exists.
9. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/RECEIPT_PR_VERGE.md` (STRICTLY <= 22 lines) with:
   - PR URL, branch, base branch, pushed commit SHA
   - 7 files added/modified
   - 3-mode R4 parity results + SHA-256 hashes of stdout
   - Existing suite status (`test_verge_independent.py`)
   - Hygiene audit status (`audit_hygiene.py ok=True`)
   - Worktree removal confirmed
