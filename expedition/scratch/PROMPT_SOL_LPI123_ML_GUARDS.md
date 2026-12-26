# Task: Package Clean-Room Exact-Arithmetic Guards from `LPI-123` into `Moissanite-Labs` (`transverse-interp` + `siliquant`)

## Mission & Org Routing (`LPI-122` Compliant — ZERO `Foundation-0/f0` Clutter!)
Translate the verified exact-arithmetic boundary theorems from `$HOME/Projects/expedition/scratch/portal_jacksonjp0311/PORTAL_JACKSONJP0311_REPORT.md` and `stage1_probe.py` into **two clean-room, zero-dependency, strictly disjoint production guard PRs** inside **`Moissanite-Labs`**:
1. **`Moissanite-Labs/transverse-interp`** (branch `feat/rollout-sign-and-d4-guards`):
   - Drop-in exact-$\mathbb{Q}$ module + pytest suite (check existing package layout & open PRs `#26..#31` first so it is **100% file-disjoint** from `#26..#31`!):
     - **Discrete Signed-Permutation ($D_4$ / Real Pauli Subgroup) Zero-Collapse & Mixed-Gram Guard:** Exact rational verification of the 8-element group closure $\{\pm I, \pm X, \pm Z, \pm XZ\}$, operator-norm contraction bound $\|gI+(1-g)M\|_2 \le g+(1-g)(1-a_0) \le 1$, exact detection of mixed-Gram degeneracy / one-step zero-annihilation (`g=1/3, e=5/6, route=3/4` witness + equal-logit zero barycenter), and discrete-edge abstention / path-distribution audit.
     - **Mid-Rollout Prefix-Sign Parity & Exact Soft-Rollout Shift Guard ($\mathbb{Z} \rtimes \{\pm 1\}$):** Exact computation of prefix-sign reversal $P(T_t(Q(x))) - P(Q(x)) = st$ + compensated insertion $st$ (eliminating the `3,552/12,288` sign-reversal failures), exact weighted-rollout shift law $\Delta_{\mathrm{raw}} = \frac{t a m}{\max(w + c m, 1/4)}$ with conditioning / abstention guard when $am \approx 0$ or $w + cm < 1/4$, and exact reachability-interval witness generator $[-5-3L, 5+3L]$.
2. **`Moissanite-Labs/siliquant`** (branch `feat/lowrank-spectral-rank-guards`):
   - Drop-in exact-$\mathbb{Q}$ module `siliquant/lowrank_spectral_guards.py` + `tests/test_lowrank_spectral_guards.py` (check open PRs `#196..#202` first so it is **100% file-disjoint** from `#196..#202`!):
     - **Scale-Normalized Effective-Rank & Spectral Energy Guard:** Exact rational / float-safe normalization $\tilde{\sigma}_i = \sigma_i / \sigma_{\max}$ prior to thresholding (preventing catastrophic rank-collapse when equal singular values such as $10^{-16}$ fall below raw $10^{-30}$ energy cutoffs while true entropy rank is `2`).
     - **Exact Two-QR Low-Rank Factor Product (`BA = Q(RS^T)V^T`) Spectral Invariant Verifier:** Zero-dep exact-$\mathbb{Q}$ Newton power-sum / Gram trace & top-$k$ spectral-share verification (including rank-deficient factors and width-$2r$ centered residual factors) plus precision-audit threshold guards.

## Mandatory Clean-Room, `apros` & Hygiene Constraints
- **100% Clean-Room Implementation:** DO NOT copy or port any third-party source code! Implement purely from the mathematical specifications and exact-$\mathbb{Q}$ boundary theorems in `PORTAL_JACKSONJP0311_REPORT.md` / `stage1_probe.py`.
- **MANDATORY `apros` (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE writing README/docstrings/PR descriptions.
- **Strict Public Hygiene:** ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `M2ML-*`, `S179`, `W12S`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO host paths, ZERO secrets, ZERO AI vendor/model names, ZERO `Co-Authored-By`, `WEIGHTS=0`, `0` bare `assert`s (use explicit `if not ...: raise ValueError(...)` / `pytest` or helper raises — check repo test style so `aletheia audit-check` passes with `0` bare `assert`s!).
- Git author: `Ahraz Arifuddin <shahid@askaconsult.com>`.
- Verify BOTH modules & test suites under all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) + `pytest` + `$HOME/.local/bin/aletheia audit-check --safety-scan`.
- **ZERO `lake build`, ZERO GPU runs, `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.**
- Work ONLY in `$HOME/.cache/aletheia-work/lpi123-ml-guards/` via HTTPS clones and `rm -rf $HOME/.cache/aletheia-work/lpi123-ml-guards` before exiting (`CLEANUP_OK=YES`).
- Poll CI briefly (up to 90s) on both PRs (`0` failed checks) and write a `<=25`-line receipt at `$HOME/Projects/expedition/scratch/lpi123_ml_guards_receipt.txt`:
  `TRANSVERSE_PR_URL=...`
  `TRANSVERSE_SHA=...`
  `TRANSVERSE_DISJOINT_FROM_26_31=YES`
  `TRANSVERSE_PYTEST=...`
  `TRANSVERSE_SELF_TEST=...`
  `SILIQUANT_PR_URL=...`
  `SILIQUANT_SHA=...`
  `SILIQUANT_DISJOINT_FROM_196_202=YES`
  `SILIQUANT_PYTEST=...`
  `SILIQUANT_SELF_TEST=...`
  `VERIFY_3X_I=PASS`
  `AUDIT_CHECK=PASS`
  `SAFETY_SCAN=PASS (0 findings)`
  `BARE_ASSERTS=0`
  `CI_FAILED=0`
  `LAKE_BUILDS=0`
  `GPU_RUNS=0`
  `SPEND_USD=0`
  `THIRD_PARTY_PRS=0`
  `CLEANUP_OK=YES`
