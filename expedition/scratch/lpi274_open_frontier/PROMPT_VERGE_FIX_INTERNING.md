You are fixing a concrete test failure inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (branch `feat/hash-cons-dag-and-library-interning` on `Foundation-0/verge`) and completing the verified local commit.

### Exact Failure Observed
Running `python3 -I -B tests/test_library_interning.py` fails at line 327 (`_factoring_fixture`):
```
File "tests/test_library_interning.py", line 327, in _factoring_fixture
  require(result["shorter_theorems"] == 6, f"Every theorem repeats a closed proof: {result}")
RuntimeError: Every theorem repeats a closed proof: {'base_total': 297, 'ef_total': 296, 'new_constants': 1, 'delta_k': 1, 'shorter_theorems': 2}
```

### Tasks
1. Inspect `tests/test_library_interning.py` (especially `_factoring_fixture`) and `verge/subterm_factoring.py` (and `verge/lean_axiom_auditor.py` if relevant) to diagnose the exact root cause why only `1` new constant / `2` shorter theorems were factored instead of `6`.
   - Do NOT weaken `require(result["shorter_theorems"] == 6, ...)` or any adversarial check!
   - Fix the real root cause cleanly (e.g., why Lean 4.37.1 vs 4.36.0 elaboration or the factoring planner / overlap accounting / AST matching only matched 2 of the 6 theorems, or check if `lean --version` matters — note CI uses Lean 4.36.0 and local default may be 4.37.1; verify it works cleanly under BOTH if both are installed!).
2. Run ALL three R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1` on:
   - `tests/test_library_interning.py`
   - `tests/test_verge_independent.py`
   - `tests/test_di1_and_oracles.py`
   Confirm exit `0` and byte-identical stdout across all three modes for each test!
3. Also verify `verge/benchmark.py --target VergeCore=lean:VergeCore --out /tmp/verge_bench_check.json` exits `0` (then remove `/tmp/verge_bench_check.json`).
4. Complete the `## Verification` section at the bottom of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` with concise, factual verification bullets (strictly following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: ZERO em/en dashes, ZERO internal IDs, ZERO host paths, ZERO model/vendor names).
5. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt/README.md [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` and confirm `0 failure(s), 0 warning(s)`.
6. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge-verify.*` and confirm zero `__pycache__` or stray untracked files inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt`, and zero em/en dashes or host paths in `git diff`.
7. Stage all intended files (`git add -A`) and make ONE clean local commit on `feat/hash-cons-dag-and-library-interning` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Do NOT run `git push` or `gh pr create`.
8. Write a compact `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/VERGE_ITEMS23_FINISH_RECEIPT.md` with commit SHA, root cause fixed, exact 3-mode R4 test hashes, and `apros` gate result.
