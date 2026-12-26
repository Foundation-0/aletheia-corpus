# Stage `HasseWeilZeros.lean` Stacked PR onto `Foundation-0/math0#294`

## Inputs (Verified & Complete)
- Verified draft: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilZerosDraft.lean`
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_CRITICAL_STRIP_ZEROS.md`
- Parent PR `#294` branch: `feat/hasse-weil-fe-and-modularity-refutation` (HEAD `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57` on `https://github.com/Foundation-0/math0.git`).
- Warm read-only `.lake` caches (COPY from, NEVER modify in place!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/.hw-zeros/` (check if compiled `.olean`s exist here too, or recompile cleanly after copying `.lake` from `#291` cache).

## Exact Steps
1. Clone `https://github.com/Foundation-0/math0.git` cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_zeros/repo`, checkout branch `feat/hasse-weil-fe-and-modularity-refutation` (confirm HEAD `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57`), and create stacked branch `feat/hasse-weil-zeros-critical-strip`.
2. Inspect `studies/bsd-further-transfers/hasse-weil/` (`lakefile.toml`, `CheckFE.lean`, `HasseWeilFE.lean`, `HasseWeilParity.lean`, `README.md`) and `.github/workflows/` to match PR `#294`'s exact conventions, module naming, and CI checks.
3. Add `studies/bsd-further-transfers/hasse-weil/HasseWeilZeros.lean` from `HasseWeilZerosDraft.lean` (adjusting module/imports cleanly if needed so it imports `HasseWeilFE` and `HasseWeilParity` cleanly rather than duplicating definitions; zero `sorry`/`admit`/`axiom`/`native_decide`, zero warnings under `-DautoImplicit=false -DwarningAsError=true`).
4. Update:
   - `studies/bsd-further-transfers/hasse-weil/lakefile.toml` (add `HasseWeilZeros` to `roots` / library config matching `HasseWeilFE` & `HasseWeilParity`),
   - `studies/bsd-further-transfers/hasse-weil/CheckFE.lean` (add `#print axioms` and exact signature `#check`s for all 10 headline theorems of `Math0.HasseWeilZeros`: `continuation`, `LSeries_ne_zero_of_three_halves_lt`, `lambda_ne_zero_outside_critical_strip`, `lambda_zero_mem_critical_strip`, `trivial_zeros_iff`, `trivial_zero_simple`, `trivial_zero_deriv`, `lambda_reflect_eq_zero_iff`, `analyticOrderAt_lambda_reflect`, `analyticOrderAt_lambda_ne_top`),
   - `studies/bsd-further-transfers/hasse-weil/README.md` (concise, honest scope: closed critical strip `[1/2, 3/2]`, allows boundary zeros, makes no critical-line/GRH claim, zero internal IDs, zero `/home/` paths, zero model/vendor names),
   - `.github/workflows/` CI workflow for `hasse-weil` so CI also builds & `leanchecker -v`-verifies `HasseWeilZeros` + `CheckFE`.
5. Copy the warm `.lake` directory from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake` into the staged `studies/bsd-further-transfers/hasse-weil/.lake` (do NOT modify the source cache; make sure `.lake` stays gitignored/untracked!) and run:
   - `lake build HasseWeilFE HasseWeilParity ModularityRat ModularityObstruction HasseWeilZeros CheckFE` (RC=0, 0 warnings),
   - `$HOME/.local/bin/leanchecker -v HasseWeilZeros` (RC=0; do NOT run `--fresh` over all 9,000 Mathlib modules),
   - Confirm `#print axioms` in `CheckFE` gives ONLY subsets of `{propext, Classical.choice, Quot.sound}`,
   - Run `rg` scan over all tracked files in the diff for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial|/home/|Track S|LPI-|EXP-|SOP-|CS-|Co-Authored-By` (confirm `RG_EXIT=1` / zero leaks),
   - Verify `git status` shows NO untracked `.lake` or temp files in git index, `git diff --check` RC=0.
6. Commit cleanly on `feat/hasse-weil-zeros-critical-strip` with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (NO `Co-Authored-By`, do NOT push!).

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_ZEROS_PR.md` with exact commit SHA, base SHA, changed files, `lake build` + `leanchecker -v` status, `#print axioms` check count, and hygiene `RG_EXIT=1`.
