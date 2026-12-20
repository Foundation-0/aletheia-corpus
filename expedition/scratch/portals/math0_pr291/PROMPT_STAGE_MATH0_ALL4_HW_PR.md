# Finalize Flagship `Foundation-0/math0` PR: Hasse–Weil FE + Analytic Parity + Repaired Width-1 Modularity + `ModularityConjecture` Refutation

**STRICT RULES:** Do NOT push, do NOT run `gh`, NEVER modify `$HOME/Projects/expedition/scratch/portals/bsd_further_1337/repo`.

Your staging repo `$HOME/Projects/expedition/scratch/pr_stage/pr_math0_hw_fe_and_modularity_refute/repo` (branch `feat/hasse-weil-fe-and-modularity-refutation`) ALREADY has the warm `.lake/` build cache AND `HasseWeilFE.lean`, `ModularityObstruction.lean`, `CheckFE.lean`, `lakefile.toml`, `README.md`, `.github/workflows/bsd-further-transfers-ci.yml` staged!

Now add the two newly `leanchecker -v`-verified modules from `$HOME/Projects/expedition/scratch/portals/math0_pr291/` cleanly into `studies/bsd-further-transfers/hasse-weil/`:
1. `HasseWeilParity.lean` (adapted cleanly from `$HOME/Projects/expedition/scratch/portals/math0_pr291/HasseWeilParityDraft.lean`, importing `HasseWeilFE` instead of `HasseWeilFEDraft`).
2. `ModularityRat.lean` (adapted cleanly from `$HOME/Projects/expedition/scratch/portals/math0_pr291/ModularityRatDraft.lean`, importing `HasseWeilFE` instead of `HasseWeilFEDraft`).
3. Update `CheckFE.lean` (or `CheckAll.lean` — keep `CheckFE.lean` name cleanly) so it `#check`s and `#print axioms` on ALL FOUR headline theorems:
   - `Math0.HasseWeilFE.functionalEquation` & `Math0.HasseWeilFE.certified`
   - `Math0.HasseWeilParity.analyticParity` & `Math0.HasseWeilParity.rootNumber_neg_one_vanishes`
   - `Math0.ModularityRat.modularity_rat` & `WeierstrassCurve.eulerAp_of_goodReduction`
   - `ModularityConjecture.refute`
4. Update `studies/bsd-further-transfers/hasse-weil/lakefile.toml`, `studies/bsd-further-transfers/README.md`, and `.github/workflows/bsd-further-transfers-ci.yml` cleanly so CI builds and verifies ALL FOUR modules + `CheckFE`!
5. Run inside `studies/bsd-further-transfers/hasse-weil`:
   - `lake build HasseWeilFE ModularityObstruction HasseWeilParity ModularityRat CheckFE` (must exit 0, 0 warnings on our files — should be fast on the warm `.lake/`!).
   - Run `lake env "$HOME/.local/bin/leanchecker" -v` (WITHOUT `--fresh`, since `--fresh` replays all 9,000+ Mathlib modules and hits timeout!) on each of `HasseWeilFE`, `ModularityObstruction`, `HasseWeilParity`, `ModularityRat` (all 4 must exit 0!).
   - Capture exact `#print axioms` output from `CheckFE` (confirm strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero custom axioms).
6. Run hygiene scan on all staged/modified files (`RG_EXIT=1` for internal IDs `LPI-|SOP-|EXP-|CS-|KG-|AUDIT-|Track S`, `/home/` paths, model/CLI names, `Co-Authored-By`; confirm `.lake/` untracked; `git diff --cached --check` exit 0).
7. Commit cleanly on `feat/hasse-weil-fe-and-modularity-refutation` as `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` with message `"Add Hasse–Weil functional equation, analytic parity, repaired width-1 modularity, and formal-conjectures refutation"`. Confirm `git status -sb` is completely clean.
8. Write a crisp `<=25` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_FE_PR.md` with commit SHA, base SHA (`cd2afeb9` or `origin/main` — check `git log -n 3 --oneline`!), exact file list, build + `leanchecker -v` + `#print axioms` results, and `RG_EXIT=1`.
