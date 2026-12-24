# Continue Staging Stacked PR `#295` (`HasseWeilZeros.lean` + `HasseWeilRealAxis.lean`) onto `Foundation-0/math0#294`

## Already-Warm Staging Directory (DO NOT RE-CLONE OR WIPE `.lake`!)
- Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_zeros/repo`
- Branch: `feat/hasse-weil-zeros-critical-strip` (stacked on `#294` `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57`; 879+ dependency modules are ALREADY compiled in `studies/bsd-further-transfers/hasse-weil/.lake`!).
- Verified peer drafts to bundle TOGETHER in this single stacked PR:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilZerosDraft.lean` (10 theorems, `leanchecker -v` PASS, receipt `RECEIPT_HW_CRITICAL_STRIP_ZEROS.md`)
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilRealAxisDraft.lean` (16 theorems, `leanchecker -v` PASS, receipt `RECEIPT_HW_REAL_AXIS.md`)

## Exact Steps
1. Check `git status` and what is already in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_zeros/repo/studies/bsd-further-transfers/hasse-weil/`.
   - **Tip to finish fast:** Check if `.hw-zeros` or `.hw-realaxis` under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/` already have any remaining `.olean` files for the 1,378 OAI modules that you can copy read-only into the staged `.lake` if timestamps match — otherwise simply let `lake build` finish the remaining ~500 OAI modules already in progress!
2. Ensure BOTH modules are cleanly integrated under `studies/bsd-further-transfers/hasse-weil/`:
   - `HasseWeilZeros.lean` (importing `HasseWeilFE`, matching `Math0.HasseWeilZeros` namespace),
   - `HasseWeilRealAxis.lean` (importing `HasseWeilFE` and `HasseWeilZeros`, matching `Math0.HasseWeilRealAxis` namespace).
   - Both compile with `-DautoImplicit=false -DwarningAsError=true`, ZERO warnings, ZERO `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`.
3. Update:
   - `studies/bsd-further-transfers/hasse-weil/lakefile.toml` (add BOTH `HasseWeilZeros` and `HasseWeilRealAxis`),
   - `studies/bsd-further-transfers/hasse-weil/CheckFE.lean` (add `#print axioms` and exact `#check` signatures for ALL 10 theorems of `Math0.HasseWeilZeros` AND ALL 16 theorems of `Math0.HasseWeilRealAxis`, keeping all 26 existing checks intact!),
   - `studies/bsd-further-transfers/hasse-weil/README.md` (concise, honest scope covering `HasseWeilFE`, `HasseWeilParity`, `ModularityRat`, `ModularityObstruction`, `HasseWeilZeros`, `HasseWeilRealAxis`: closed strip `[1/2, 3/2]`, allows boundary zeros, no critical-line/GRH claim; ZERO internal IDs, ZERO `/home/` paths, ZERO model/vendor names),
   - `.github/workflows/` CI workflow for `hasse-weil` so CI builds & `leanchecker -v`-verifies `HasseWeilZeros`, `HasseWeilRealAxis`, and `CheckFE`.
4. Build & Verify (inside `studies/bsd-further-transfers/hasse-weil/`):
   - `lake build HasseWeilFE HasseWeilParity ModularityRat ModularityObstruction HasseWeilZeros HasseWeilRealAxis CheckFE` (RC=0, 0 warnings),
   - `$HOME/.local/bin/leanchecker -v HasseWeilZeros` (RC=0),
   - `$HOME/.local/bin/leanchecker -v HasseWeilRealAxis` (RC=0),
   - Confirm `#print axioms` in `CheckFE` outputs ONLY subsets of `{propext, Classical.choice, Quot.sound}` on ALL 52 checks,
   - Run `rg` over all tracked files in the diff for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial|/home/|Track S|LPI-|EXP-|SOP-|CS-|Co-Authored-By` (`RG_EXIT=1`),
   - Verify `.lake/` is untracked/ignored, `git status` clean, `git diff --check` RC=0.
5. Commit cleanly on `feat/hasse-weil-zeros-critical-strip` with author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>` (NO `Co-Authored-By`; do NOT push!).

Write a `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_ZEROS_PR.md` with exact commit SHA, base SHA, changed files, `lake build` + both `leanchecker -v` statuses, total `#print axioms` check count, and `RG_EXIT=1`.
