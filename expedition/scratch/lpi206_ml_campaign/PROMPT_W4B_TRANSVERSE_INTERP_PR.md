You are executing Strike W4-B (LPI-207 / SOP-11b): Package and Open a Clean PR of Our Verified Mathematical Interpretability Tomography Toolkit in `transverse-interp`.

CRITICAL CONSTRAINTS:
- FIRST inspect `[REDACTED_SECRET:unix_home_path]/Projects/transverse-interp` (or find the local clone of `transverse-interp` under `$HOME/Projects/`). Check `git remote -v` and confirm it belongs to one of our 6 own public GitHub orgs (`siliconcordat`, `aska-physical`, `Foundation-0`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`). If it does NOT belong to one of those 6 orgs, STOP and report cleanly without pushing!
- Check existing branches, open PRs (`gh pr list --state open --limit 20`), and repo structure/conventions/tests so our PR integrates cleanly without duplicating existing work or breaking conventions.
- Use `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`, `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.
- ZERO bare `assert` statements in any shipped Python files (tests can use `unittest` `self.assert*` or explicit raises — keep `0` bare `assert` statements across all new files!).
- ZERO internal IDs (`LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Track S*`, `EXP-ML*`, `W2-C`, `W3-A`, `W3-B`, etc.) in the PR code, README, or PR title/body! Write clean, rigorous, self-contained scientific prose and clean API names.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`), ZERO secrets, `WEIGHTS=0` (no model weights or large JSON dumps in git).
- STRICTLY CPU-only & offline for tests (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`).

WHAT TO PACKAGE FROM `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`:
Inspect our verified tomography scripts (e.g., `probe_t3_interp_tomography.py`, `probe_w2c_universal_cathedral.py`, `probe_w3a_cartan_circuits.py`, `probe_w3b_causal_cathedral_surgery.py`, and their reports) and build a clean, modular, self-contained package/module inside `transverse-interp` (matching the repo's exact folder layout!) implementing:
1. **Cathedral Geometry & Hyperbolicity Tomography**: Layerwise bi-Lipschitz distortion `kappa`, angular vs radial update decomposition on `S^{d-1}`, Gromov 4-point hyperbolicity `delta_E`, and spherical excess diagnostics.
2. **Cartan Lie-Algebra & Subblock Homeostasis Decomposition**: Exact `gl(d) = sym(d) + so(d)` skew/symmetric decomposition of attention `W_O W_V` with Gaussian orthogonal-invariant null, Attn-vs-MLP cosine anti-alignment and radial correlation, and antipodal neuron pair census.
3. **Causal Cathedral Surgery Operators**: Exact hook-free / hook-based interventional operators (`radial_zero`, `sphere_lock`, `angular_zero`, `matched_random_tangent_zero`, joint-interior radial ablation, and SVD rank-`r` update truncation) with full-vocabulary forward KL and argmax flip accounting.
4. **Synthetic Unit Tests (Fast, Pure-CPU, Offline, No Model Downloads Needed!)**: Verify exact mathematical identities (Cartan Frobenius orthogonality `||S||_F^2 + ||A||_F^2 = ||M||_F^2`, `radial_zero` exact orthogonality, `sphere_lock` exact norm invariance, `angular_zero` exact direction preservation, Gromov `delta = 0` on exact trees, matched-tangent norm equality, and full 3x R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`)!

WORKFLOW:
1. Work in a clean git worktree or clean clone under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/transverse_interp_pr_work/` (do NOT dirty the main working copy at `$HOME/Projects/transverse-interp`!).
2. Create branch `feat/cathedral-cartan-causal-tomography` from latest `origin/main` (or default branch).
3. Implement module + concise doc/README section + synthetic unit test suite.
4. Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on the test suite, check `0` bare asserts via Python AST, verify `0` `/home/` paths, `0` internal IDs, `0` weights.
5. Push branch and open a clean PR on GitHub (`gh pr create`)! Check `gh pr view` to confirm PR URL and clean diff.
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W4B_TRANSVERSE_PR.md` (STRICTLY <= 25 lines: repo, PR URL, branch, commit SHA, files added, test counts across all 3 R4 modes, AST/hygiene check verdicts).
