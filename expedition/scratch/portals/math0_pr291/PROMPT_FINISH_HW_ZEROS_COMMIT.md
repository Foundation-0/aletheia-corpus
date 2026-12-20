# Finish Final Verification & Commit for Stacked PR `#295` (`HasseWeilZeros` + `HasseWeilRealAxis`)

Repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_zeros/repo`
Branch: `feat/hasse-weil-zeros-critical-strip` (parent `#294` `4fdfc2be41b05b609a6ebdbedb185af6d6e83d57`).

The full 10,316-job `lake build` ALREADY PASSED with zero warnings and 52/52 clean axiom checks (`[propext, Classical.choice, Quot.sound]`). Do NOT rebuild from scratch!

## Exact Steps
1. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_zeros/repo/studies/bsd-further-transfers/hasse-weil/`:
   - Run `$HOME/.local/bin/leanchecker -v HasseWeilZeros` (confirm RC=0) — set `LEAN_PATH` via `lake env $HOME/.local/bin/leanchecker -v HasseWeilZeros` (do NOT run `--fresh`).
   - Run `lake env $HOME/.local/bin/leanchecker -v HasseWeilRealAxis` (confirm RC=0).
   - Confirm `lake build HasseWeilFE HasseWeilParity ModularityRat ModularityObstruction HasseWeilZeros HasseWeilRealAxis CheckFE` is a fast no-op (RC=0, 0 warnings).
2. Check `.github/workflows/` includes `HasseWeilZeros` and `HasseWeilRealAxis` in the `hasse-weil` workflow, and check `studies/bsd-further-transfers/hasse-weil/README.md` accurately describes all 6 modules with honest scope (closed strip `[1/2, 3/2]`, boundary zeros allowed, no GRH claim).
3. Run `rg` scan over all modified/new tracked files for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial|/home/|Track S|LPI-|EXP-|SOP-|CS-|Co-Authored-By` (confirm `RG_EXIT=1`, 0 hits).
4. Verify `.lake/` is untracked/gitignored, `git diff --check` RC=0, and commit cleanly on `feat/hasse-weil-zeros-critical-strip` with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` (NO `Co-Authored-By`; do NOT push!).

Write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_ZEROS_PR.md` with exact commit SHA, base SHA, changed files, both `leanchecker -v` RCs, `#print axioms` count (52/52), and `RG_EXIT=1`.
