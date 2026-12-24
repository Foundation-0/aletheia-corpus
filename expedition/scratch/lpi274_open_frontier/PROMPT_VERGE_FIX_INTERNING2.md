Finish the remaining fixture fix and verified local commit inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt` (branch `feat/hash-cons-dag-and-library-interning` on `Foundation-0/verge`).

Prior pass already fixed the 6-theorem factoring bug; the remaining issue in `tests/test_library_interning.py` is the `Classical.em` axiom set check (`Classical.em` depends on `Quot.sound` and `propext` in addition to `Classical.choice`).

### Exact Tasks
1. Run `LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/test_library_interning.py` to see the exact remaining failure, fix it cleanly at the root cause (without weakening any genuine adversarial/soundness check!).
2. Verify ALL three R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `LEAN_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1` pass with exit code `0` and byte-identical stdout on:
   - `tests/test_library_interning.py`
   - `tests/test_verge_independent.py`
   - `tests/test_di1_and_oracles.py`
3. Append concise, factual verification bullets under `## Verification` in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` (strictly following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: ZERO em/en dashes, ZERO internal IDs, ZERO host paths, ZERO model/vendor names).
4. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt/README.md [REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_pr_body.md` -> MUST be `0 failure(s), 0 warning(s)`.
5. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge-verify.*` and confirm zero `__pycache__` or stray untracked files inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-wt/verge_items23_wt`, and zero em/en dashes or host paths in `git diff`.
6. Stage all intended files (`git add -A`) and make ONE clean local commit on `feat/hash-cons-dag-and-library-interning` with:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
   Do NOT run `git push` or `gh pr create`.
7. Write a compact `<=18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/VERGE_ITEMS23_FINISH_RECEIPT.md` with commit SHA, exact root causes fixed, 3-mode R4 hashes, and `apros` gate result.
