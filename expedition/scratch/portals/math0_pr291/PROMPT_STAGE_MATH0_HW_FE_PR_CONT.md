# Continuation: Finish Build, `leanchecker`, Hygiene, and Commit for `pr_math0_hw_fe_and_modularity_refute`

**STRICT RULES:** Do NOT push, do NOT run `gh`, NEVER touch `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo`.

Your staging repo `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_fe_and_modularity_refute/repo` (branch `feat/hasse-weil-fe-and-modularity-refutation`) ALREADY has all 6 files staged (`HasseWeilFE.lean`, `ModularityObstruction.lean`, `CheckFE.lean`, `lakefile.toml`, `README.md`, `.github/workflows/bsd-further-transfers-ci.yml`) and 349+ dependencies already compiled in `.lake/`.

Execute ONLY these steps:
1. Inside `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_fe_and_modularity_refute/repo/studies/bsd-further-transfers/hasse-weil`:
   - Finish `lake build HasseWeilFE ModularityObstruction CheckFE` (must exit 0, 0 warnings on our new files).
   - Run `lake env "$HOME/.local/bin/leanchecker" --fresh HasseWeilFE` and `lake env "$HOME/.local/bin/leanchecker" --fresh ModularityObstruction` (must exit 0).
   - Verify `#print axioms` output from `CheckFE` (`Math0.HasseWeilFE.functionalEquation`, `Math0.HasseWeilFE.certified`, `ModularityConjecture.refute` = `[propext, Classical.choice, Quot.sound]` only, 0 `sorry`/custom axioms).
2. Hygiene scan on the 6 staged files: `RG_EXIT=1` for internal IDs (`LPI-|SOP-|EXP-|CS-|KG-|AUDIT-|Track S`), `/home/` paths, model/CLI names, `Co-Authored-By`; confirm `.lake/` is untracked & gitignored; `git diff --cached --check` exit 0.
3. Commit cleanly as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` on `feat/hasse-weil-fe-and-modularity-refutation`, confirm `git status -sb` clean.
4. Write a concise `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_FE_PR.md` with commit SHA, base SHA, exact files, build/`leanchecker`/`#print axioms` results, and hygiene status.
