Continue staging PR #296 (`HasseWeilGlobalParity`) in the EXISTING warm staging repository:
`$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_global_parity/repo`

DO NOT wipe or re-clone `.lake`! The previous run nearly finished `lake build` in `studies/bsd-further-transfers/hasse-weil`.

Complete these steps cleanly:
1. Check `git status` and `git branch` in `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_global_parity/repo`. Ensure you are on branch `feat/hasse-weil-global-parity` stacked directly on `feat/hasse-weil-zeros-critical-strip` (`72f074a8`), with `HasseWeilGlobalParity.lean` (14 theorems), updated `CheckFE.lean` (66 axiom checks), `lakefile.toml`, `README.md`, and CI workflow in place.
2. Inside `studies/bsd-further-transfers/hasse-weil`:
   - Finish `lake build` (must exit 0 with 0 warnings on `HasseWeilGlobalParity` and `CheckFE`).
   - Run `lake env lean CheckFE.lean` and confirm all 66/66 reported theorem axiom sets are strictly a subset of `{propext, Classical.choice, Quot.sound}` (ZERO `sorryAx`, custom axioms, or `Lean.ofReduceBool`).
   - Run `lake env "$HOME/.local/bin/leanchecker" -v HasseWeilGlobalParity` and confirm exit code `0`.
3. Run hygiene scan on all new/modified files (`sorry|admit|axiom|opaque|native_decide|implemented_by|[REDACTED_SECRET:unix_home_path]|LPI-|EXP-Q|Track S|SOP-`) and confirm `RG_EXIT=1` (zero hits). Ensure ZERO untracked temp files or `.lake/` artifacts are staged.
4. Commit all staged changes on `feat/hasse-weil-global-parity` with BOTH `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
   - Verify `git show -s --format=fuller HEAD` shows `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` for BOTH Author and Commit.
   - DO NOT push or run `gh pr create` (coordinator handles push/PR).
5. Write a concise receipt (`<=30` lines) to:
   `$HOME/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_GLOBAL_PARITY_PR.md`
   including: branch, HEAD SHA, Author/Commit lines, `lake build` status, `CheckFE.lean` axiom count (`66/66`), `leanchecker -v` RC, `RG_EXIT`, and exact list of changed files.
