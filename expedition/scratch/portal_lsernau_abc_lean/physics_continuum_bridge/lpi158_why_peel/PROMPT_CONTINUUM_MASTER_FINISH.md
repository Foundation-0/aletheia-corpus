# Finish, Verify & Open PR from `/tmp/continuum_schur_green_master_wt` (`Foundation-0/continuum`)

`/tmp/continuum_schur_green_master_wt/studies/schur-green-information-bessel/` already has `SchurGreenMaster.lean` and `verify_schur_green_master.py`!
Finish and open the PR cleanly (<120s):
1. Check `git -C /tmp/continuum_schur_green_master_wt status` and files in `studies/schur-green-information-bessel/`.
2. Run `lake build` and `lake env lean` on `SchurGreenMaster.lean` inside `studies/schur-green-information-bessel/`, confirming exit `0`, `0 sorry`, `0 warnings`, and record `#print axioms` (confirming only `[propext, Classical.choice, Quot.sound]`), exact theorem count, and SHA-256 of `SchurGreenMaster.lean`.
3. Run `verify_schur_green_master.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` confirming all 3 exit `0` with `0` bare `assert`s.
4. Ensure `studies/schur-green-information-bessel/README.md` is complete and follows `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (plain public prose, honest scope, no internal project tags or local machine paths).
5. Run a quick grep confirming zero `/home/`, `LPI-`, `SOP-`, or `sorry` matches in staged files.
6. Commit cleanly on `feat/schur-green-information-bessel-master`, `git push -u origin feat/schur-green-information-bessel-master`, open a PR against `Foundation-0/continuum` (`main`) via `gh pr create`, and remove `/tmp/continuum_schur_green_master_wt` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/continuum worktree remove /tmp/continuum_schur_green_master_wt`) cleanly afterward.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/physics_continuum_bridge/lpi158_why_peel/SUMMARY_CONTINUUM_MASTER_PR.md` (**strictly `<=25 lines`**) with: PR URL, commit SHA, Lean file path & SHA-256, exact theorem count & headline names, `#print axioms`, 3× Python receipt, and clean-grep result.
