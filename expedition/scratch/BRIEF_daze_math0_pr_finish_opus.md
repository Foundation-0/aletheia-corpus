ALETHEIA-SCOPE: pure-math

# Task: Finish Final Push & PR Creation for Prime-Mirror Cayley Scattering (`/tmp/math0_pmc` -> `Foundation-0/math0`)

A prior worker (`task-60883`) already finished the Lean 4 Theorems 1–6 build, `leanchecker` audit (`/tmp/lc_staged_root.log`, `/tmp/pmc_axioms_staged.txt`), exact-$\mathbb{Q}$ & Blaschke diagnostics, `apros` README/report, and PR staging inside `/tmp/math0_pmc` with draft PR body `/tmp/math0_pmc_pr_body.md`, and timed out right at the final push / PR step!

## Exact Steps (Fast Finish — Do Not Rebuild Lean from Scratch Unless Unverified!)
1. Inspect `/tmp/math0_pmc` (`git status`, `git branch --show-current`, `git log -n 3`, `git diff --stat origin/main`), `/tmp/lc_staged_root.log`, `/tmp/pmc_axioms_staged.txt`, `/tmp/math0_pmc_pr_body.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/daze_portal/pmc/`.
2. Check whether `feat/prime-mirror-cayley-scattering` was already pushed or a PR was already opened on `Foundation-0/math0` (`gh pr list --repo Foundation-0/math0 --head feat/prime-mirror-cayley-scattering`).
3. Verify quickly:
   - `0` `.lake/` or `__pycache__` files tracked/staged in `/tmp/math0_pmc`.
   - Zero hygiene leaks in `git diff origin/main` (`/home/`, `shahid`, `SOP-`, `LPI-`, `P538`, `EXP-`, `Track S`, `CS-`, `AUDIT-`, `claude`, `codex`, `astra`, `gemini`, `openai`, `anthropic`, `Co-Authored-By`, `sorry`). Fix any hit immediately before committing!
   - Confirm `/tmp/lc_staged_root.log` and `/tmp/pmc_axioms_staged.txt` show `RC=0` / standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); re-run `$HOME/.local/bin/leanchecker --fresh` ONLY if the logs are missing or non-zero.
   - Re-verify `3/3` R4 parity on the Python scripts in `/tmp/math0_pmc` if not already clean, making sure no `__pycache__` is left behind (`PYTHONDONTWRITEBYTECODE=1`).
4. Commit any staged/uncommitted changes cleanly with `Author: Ahraz Arifuddin <shahid@askaconsult.com>` on branch `feat/prime-mirror-cayley-scattering`, push non-force to `Foundation-0/math0`, and open the PR using `/tmp/math0_pmc_pr_body.md` (verify the PR body itself has zero hygiene leaks and follows `apros`!).
5. Write compact receipt (<= 30 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/daze_math0_pr_receipt.txt` with `PR_URL`, `BRANCH`, `COMMIT_SHA`, `FOLDER_PATH`, `LEAN_THEOREMS_COUNT`, `LEAN_THEOREMS_LIST`, `LAKE_BUILD=PASS`, `LEANCHECKER_FRESH_RC=0`, `SORRY_COUNT=0`, `AXIOMS=standard_only`, `NEGATIVE_CONTROLS`, `R4_PARITY=3/3`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `HYGIENE_LEAKS=0`, `PYCACHE=0`, `CLEANUP_OK=YES`.
