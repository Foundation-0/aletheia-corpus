# Brief: P0 Pre-Merge Review & `chance` Fix for `Foundation-0/counterfactual-harness#1`

## Objective
Address every item requested in `ahrazzle`'s pre-merge review comment (`#issuecomment-8037790950`) on `Foundation-0/counterfactual-harness#1` PLUS the `gates.py:40-54` `chance: ExactNumber = 0` fix caught by Kaizen Delta #2/#3.

## Steps
1. Read `gh pr view 1 --repo Foundation-0/counterfactual-harness --comments` (specifically comment `8037790950`) and locate the local checkout / branch for `counterfactual-harness#1` (or clone into `$HOME/Projects/expedition/scratch/sprint_dec24/cfh_pr1_fix` on the PR branch).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and apply `apros` external writing discipline (`0` em dashes, `0` internal IDs, `0` `/home/` paths, `0` model/CLI/vendor names).
3. Fix every item requested in comment `8037790950`:
   - **Fail-closed CI (`pipefail` + `all_passed == true`):** Ensure CI workflow steps use `set -euo pipefail` (or avoid `verify.py | tee` masking nonzero exit codes) AND explicitly assert `all_passed == true` on the generated JSON receipt before `cmp` comparison so 3 identical failure receipts can never pass CI!
   - **Negative fixture test:** Add an automated test / CI check confirming that a failing gate or corrupted/failing receipt causes nonzero exit and fails the verification suite.
   - **Trust-boundary documentation:** Document clearly in README / docs what the harness verifies vs. what remains the caller's trust boundary (e.g., honest metric wiring, exact counterfactual construction, CI runner environment).
4. **Fix `gates.py:40-54` (`chance: ExactNumber = 0`):**
   - Allow callers to specify analytic `chance: ExactNumber = 0` (defaulting to `0` for full backward compatibility) on shuffle/decoy collapse gates so balanced `n`-class tables (where uniform random permutation has analytic expectation `1/n`, e.g. `1/8 = 12.5%` on `8x8` XOR) can enforce `|acc - chance| <= margin` instead of falsely failing `acc < 5%`.
   - Add a balanced-table regression test covering both `chance=0` and `chance=Fraction(1, 8)` (including a negative case where accuracy exceeds `chance + margin`).
5. Re-run the full verification suite in all 3 R4 modes (`CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming `0` bare asserts, `all_passed == true`, byte-identical receipts, and negative fixture rejection.
6. Commit cleanly to the PR `#1` branch, push (`git push`), post a concise `apros`-clean reply comment on `Foundation-0/counterfactual-harness#1` summarizing each fix + commit SHA, and wait/verify GitHub Actions CI is green (`gh pr checks 1 --repo Foundation-0/counterfactual-harness`).
7. Write a `<= 15L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/SUMMARY_CFH1_REVIEW_FIX.md`.
