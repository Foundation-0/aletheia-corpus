# Stage Stacked PR `#296` (`HasseWeilGlobalParity.lean`) onto `Foundation-0/math0#295`

## Verified Input
- Verified draft: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/HasseWeilGlobalParityDraft.lean` (14 theorems, `leanchecker -v` RC=0, `[propext, Classical.choice, Quot.sound]`, exact same 1,378 OAI modules as `#294`/`#295`).
- Receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_HW_GLOBAL_PARITY_1378.md`.
- Parent PR `#295` branch: `feat/hasse-weil-zeros-critical-strip` (HEAD `72f074a8adf9baf7d68b401473b5d741647efe00` on `https://github.com/Foundation-0/math0.git`).
- Read-only warm `.lake` cache (COPY from, NEVER modify in place!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake`

## Exact Steps
1. Clone `https://github.com/Foundation-0/math0.git` cleanly into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage/pr_math0_hw_global_parity/repo`, checkout `feat/hasse-weil-zeros-critical-strip` (confirm HEAD `72f074a8adf9baf7d68b401473b5d741647efe00`), and create stacked branch `feat/hasse-weil-global-parity`.
2. Add `studies/bsd-further-transfers/hasse-weil/HasseWeilGlobalParity.lean` from `HasseWeilGlobalParityDraft.lean` (updating imports cleanly to `HasseWeilFE`, `HasseWeilParity`, `HasseWeilZeros`, `HasseWeilRealAxis`; keep `Math0.HasseWeilGlobalParity` namespace; zero warnings under `-DautoImplicit=false -DwarningAsError=true`, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`).
3. Update:
   - `studies/bsd-further-transfers/hasse-weil/lakefile.toml` (add `HasseWeilGlobalParity`),
   - `studies/bsd-further-transfers/hasse-weil/CheckFE.lean` (add `#print axioms` and exact `#check` signatures for ALL 14 theorems of `Math0.HasseWeilGlobalParity`, bringing total axiom checks from 52 → 66!),
   - `studies/bsd-further-transfers/hasse-weil/README.md` (concise, honest scope: Theorems 1–12 assume only `[E.IsElliptic]` and `WeakBSDEndpoint E`; Theorem 13 adds `[Module.Finite ℤ E.toAffine.Point]` and its companion uses the cardinal-rank bound; zero internal IDs, zero `/home/` paths, zero model/vendor names),
   - `.github/workflows/bsd-further-transfers-ci.yml` (include `HasseWeilGlobalParity` in `lake build` and `leanchecker -v`).
4. Copy the warm `.lake` directory from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/pr291_repo/studies/bsd-further-transfers/hasse-weil/.lake` into the staged `studies/bsd-further-transfers/hasse-weil/.lake` (do NOT modify the source cache; keep `.lake` gitignored/untracked!) and run:
   - `lake build HasseWeilFE HasseWeilParity ModularityRat ModularityObstruction HasseWeilZeros HasseWeilRealAxis HasseWeilGlobalParity CheckFE` (RC=0, 0 warnings),
   - `lake env $HOME/.local/bin/leanchecker -v HasseWeilGlobalParity` (RC=0; do NOT run `--fresh`),
   - Confirm `#print axioms` in `CheckFE` outputs ONLY subsets of `{propext, Classical.choice, Quot.sound}` on ALL 66 checks,
   - Run `rg` scan over all modified/new tracked files for `sorry|admit|axiom |native_decide|unsafe|implemented_by|partial|/home/|Track S|LPI-|EXP-|SOP-|CS-|Co-Authored-By` (`RG_EXIT=1`),
   - Verify `.lake/` is untracked/ignored, `git status` clean, `git diff --check` RC=0.
5. Commit cleanly on `feat/hasse-weil-global-parity` with `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"` (NO `Co-Authored-By`; do NOT push!).

Write a `<=20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291/RECEIPT_STAGE_HW_GLOBAL_PARITY_PR.md` with commit SHA, base SHA, changed files, `lake build` + `leanchecker -v` status, `#print axioms` count (66/66), and `RG_EXIT=1`.
