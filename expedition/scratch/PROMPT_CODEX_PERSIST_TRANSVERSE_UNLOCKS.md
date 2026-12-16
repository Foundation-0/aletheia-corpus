Ship `docs/FUTURE_BACK_UNLOCKS.md` + Breakthrough Tracker issue comment to `Moissanite-Labs/transverse-interp` (one of our public org repos; note the earlier pass halted because the prompt mistakenly named `Foundation-0/transverse-interp`, which is 404).

# Authoring & Hygiene Requirements
- Load `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (Ahraz Arifuddin voice, crisp causal density, British spelling where natural, honest scope).
- Author commits as `Ahraz Arifuddin <shahid@askaconsult.com>`. ZERO `Co-Authored-By`, ZERO AI/vendor names, ZERO internal IDs (`SOP-*`, `LPI-*`, `EXP-*`, `Track S*`, `CS-*`, `Portal *`, `B1..B4`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO secrets, ZERO private repo references.

# Source Material (Read-Only Reference — DO NOT leak paths)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/SOP27_WHY_PEEL_NVFP4_AND_ERZ26.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/nvfp4_attn_drift_fwht/NVFP4_ATTN_DRIFT_REPORT.md`

# Steps
1. Clone `https://github.com/Moissanite-Labs/transverse-interp.git` into `$HOME/.cache/aletheia-work/unlocks_transverse_interp`.
2. Create branch `docs/future-back-unlocks` from `main`.
3. Write `docs/FUTURE_BACK_UNLOCKS.md` (preserving existing content if present) capturing the concrete attention-geometry, basis-invariance, stabilizer-asymmetry (`D U` vs `U D` + Rothaus quadratic bent eigen-directions `x U = x` at `d = 4^m`), block-local vs global mixing (`[g, \Pi_B] = 0`), and trajectory-level Rényi-2 ESS / final-logit telescoping (`|\log \rho| <= \sum_t \sum_\ell R_{t\ell}`, Popoviciu `Var_p(\delta) <= R^2/4`) unlocks for interpretability and spectral consolidation research.
4. Run `$HOME/.local/bin/aletheia audit-check docs/FUTURE_BACK_UNLOCKS.md --safety-scan` and confirm `PASS`.
5. Commit, push branch, open PR via `gh pr create --repo Moissanite-Labs/transverse-interp --title "docs: record future-back unlocks for attention geometry and drift analysis" --body-file - <<'EOF' ... EOF`.
6. Post a concise update comment on `Moissanite-Labs/transverse-interp#1` (`gh issue comment 1 --repo Moissanite-Labs/transverse-interp --body-file - <<'EOF' ... EOF`) linking the PR and summarizing the 3 actionable unlocks.
7. Delete `$HOME/.cache/aletheia-work/unlocks_transverse_interp` AFTER verifying PR URL & commit SHA.
8. Write a compact `<=10L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/persist_transverse_unlocks_receipt.txt` with `PR_URL`, `COMMIT_SHA`, `TRACKER_ISSUE_URL`, `AUDIT_CHECK`, `WORKTREE_CLEANED`.
