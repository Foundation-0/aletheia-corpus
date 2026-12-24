# Autonomous Engineering Task: Exact Stability, Subspace-Shielded Editing & Looped-LM Guard Toolkit for `Moissanite-Labs/transverse-interp`

You are an autonomous non-Claude ML systems & mathematical software engineer (`devin`, `fusion`, `H4`-strict: ZERO Claude tools/APIs) implementing a clean, drop-in, unit-tested Python toolkit module inside **`Moissanite-Labs/transverse-interp`** that packages our newly proved exact-operator theorems on subspace-shielded weight editing, monotone-safe policy advantage, looped-LM quantization stability, tropical label stability, and factored-vs-shifted inverse conditioning into usable, zero-overhead library code.

## Strict Operational Rules
1. **ZERO GPU / LOW RAM (`MemAvailable < 1 GiB`):** CPU-only pure Python (`fractions.Fraction`, `int`, `math`, plus lightweight NumPy small-matrix checks `<= 32x32` using `< 200 MiB` RAM). Do NOT run `lake build`, do NOT load multi-GB weights, do NOT invoke CUDA/GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **DO NOT touch shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`). Only write inside your clean clone `$HOME/.cache/aletheia-work/transverse_interp_toolkit`, your scratch dir `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit/`, and your final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit_receipt.txt`.
3. **External Writing & Hygiene Gate:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - **ZERO** internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** AI vendor/model/CLI names, **ZERO** `Co-Authored-By` trailers.
   - Always use `--body-file - <<'EOF'` for `gh pr create` / `gh issue comment`.

## Primary Mathematical Sources on Disk (Read These 4 Compact Receipts First!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml04_isp_asafe_receipt.txt` (`Moissanite-Labs/transverse-interp#27`: right-projected `XN` edits, `EP=0`/`NEP=0`, `A_safe` & cone repair)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt` (`Foundation-0/f0#98`: tropical Newton-polygon label-stability radius $\delta_j$ & exact FWHT variance)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml09_looped_quant_receipt.txt` (`Moissanite-Labs/transverse-interp#28`: looped-LM contraction $\|(1-\eta)I+\alpha W\|_2 + |\alpha|\varepsilon \le q < 1$, Jordan sensitivity $c = \delta^2/K$, Walsh negation)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_sleep_paper_receipt.txt` + `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tangential_phys_wilkinson_receipt.txt` (`Foundation-0/f0#99` & `aska-physical/works#44`: Braid 1 Risk-vs-PSD crossover $A_{\max}^2 > 3\cdot 4^b s h$, Braid 3 Schur cross-block forgone gain $\|A^{-1} B y\|_A^2$, and inverse-distortion envelope $[1/(1+E(C,B)), 1+E(B,C)]$ with $E^2 = \operatorname{tr}((C^{-1}B-I)^2)$)

## Step-by-Step Execution Plan
1. **Inspect `Moissanite-Labs/transverse-interp` (`SOP-9` First!):**
   - Clone `https://github.com/Moissanite-Labs/transverse-interp.git` into `$HOME/.cache/aletheia-work/transverse_interp_toolkit`.
   - Check `git branch -a`, `gh pr list --repo Moissanite-Labs/transverse-interp --state open`, existing Python package/module layout, `tests/`, `pyproject.toml`, and `.github/workflows/`. Make sure your new module path has **ZERO merge conflicts** with open PRs (`#26`, `#27`, `#28`, etc.) and follows the repo's exact CI & style rules (avoid touching Lean files so Lake CI isn't triggered!).
2. **Implement Clean Drop-In Library Module (e.g., matching existing package layout or `exact_stability/` / `transverse_interp/exact_stability.py`):**
   Implement **5 deterministic, typed, pure-Python (`Fraction`/`int` + optional float/NumPy) primitives** with clear docstrings and explicit Law-4 scope/obstruction notes:
   1. **Subspace-Shielded Composable Weight Editing (`right_project_edit`, `check_invariance`, `schur_forgone_gain`):**
      - Given projector $P$ ($N = I - P$) and proposed edit $X$, compute right-projected edit $XN$ (preserving exact $EP = 0$ pointwise invariance while retaining $\|PXN\|_F^2$ energy lost by two-sided $NXN$), verify exact invariance predicates ($NEP = 0$ invariant, $EP = 0$ pointwise), and compute the Haynsworth Schur cross-block forgone consolidation gain $\|A^{-1} B y\|_A^2$ (vanishing iff $By = 0$). Explicitly document nonlinear span-escape obstructions (`ReLU`/`SiLU`/`LayerNorm`).
   2. **Monotone-Safe Group-Relative Advantage (`a_safe_advantages`, `partial_credit_positive_check`):**
      - Compute $A_{\text{safe}}$ guaranteeing `0` wrong-answer positive advantages ($-k/G$ for binary wrong answers, full-credit coefficients preserved, partial-credit positive iff $\alpha n_0 > (1-\alpha)k$) and check projected Gram row-weight non-positivity for guarded policy steps (explicitly documenting centering loss and non-universal probability safety without cone repair).
   3. **Weight-Tied Looped-LM Quantization Stability Guard (`looped_contraction_margin`, `jordan_destabilization_threshold`, `walsh_error_negation_check`):**
      - Evaluate the exact robust contraction margin $q = \|(1-\eta)I + \alpha W\|_2 + |\alpha|\varepsilon$ ($q < 1 \implies$ uniform error ceiling $H\varepsilon/\gamma$ for matched damped reference), exact $2\times 2$ Jordan sensitivity $c = \delta^2/K$ and cubic neutral growth $K^2\binom{T}{3}$, and runtime gauge commutation $[W, G]P = 0$.
   4. **Braid-1 Risk-vs-PSD Crossover & Inverse-Distortion Guard (`risk_psd_phase_check`, `inverse_distortion_envelope`):**
      - Test exact crossover $A_{\max}^2 > 3\cdot 4^b s h$ separating safe risk-optimal PC-WSC damping from the Wilkinson caustic-collision regime, AND compute the exact symmetric inverse-distortion envelope $[1/(1+E(C,B)), 1+E(B,C)]$ with $E^2 = \operatorname{tr}((C^{-1}B - I)^2)$ quantifying when diagonal inflation introduces severe radial inverse distortion vs factored principal-axis storage!
   5. **Tropical Upper-Hull Label-Stability Radius (`tropical_label_radius`, `fwht_sign_variance`):**
      - Compute exact 1D/piecewise-linear upper-hull stability radius $\delta_j = \operatorname{dist}_\infty(p_j, \operatorname{conv}(\text{rivals}) + \text{downward ray})/2$ for independent slope+bias boxes and exact Walsh–Hadamard + random-sign variance $2(\|x\|_2^4 - \|x\|_4^4)/d^2$ (explicitly documenting the spiky-vs-flat tradeoff!).
3. **Comprehensive Tests, Standalone `3x -I` Verifier & Hygiene:**
   - Add unit tests matching the repo's test runner (e.g., `tests/test_exact_stability.py`) covering exact `Fraction` identities, negative controls / adversarial counterexamples (nonlinear `ReLU` span escape, `A_safe` eliminating positive wrong advantages, Jordan `c = \delta^2/K` instability, Braid-1 caustic collision when $A_{\max}^2 \le 3\cdot 4^b s h$, high-aspect-ratio diagonal inflation error vs factored precision, spiky vs flat FWHT variance reversal).
   - Write a standalone zero-bare-assert verifier script (`verify_exact_stability.py`) and run **3x `-I` byte-identical parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), plus `pytest` if configured.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on every new/modified Python file (`0` findings, `PASS`).
4. **Commit, Push, Open PR on `Moissanite-Labs/transverse-interp` & Cleanup:**
   - Branch: `feat/exact-stability-toolkit`.
   - Commit cleanly as `Ahraz Arifuddin <shahid@askaconsult.com>` (`0` `Co-Authored-By`, `0` internal IDs, `0` host paths).
   - Push to `origin` (`Moissanite-Labs/transverse-interp`) and open PR via `gh pr create --repo Moissanite-Labs/transverse-interp --base main --head feat/exact-stability-toolkit --title "..." --body-file - <<'EOF'`.
   - Check hosted GitHub Actions CI (`gh pr checks`) and post a brief `apros` comment on `Moissanite-Labs/transverse-interp#1` (Breakthrough Tracker).
   - After push & PR creation succeed, remove `$HOME/.cache/aletheia-work/transverse_interp_toolkit` (`CLEANUP_OK=YES`).
5. **Write Final Receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/transverse_interp_toolkit_receipt.txt`:**
   Include: `VERDICT`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `MODULE_PATH`, `TEST_COUNTS`, `VERIFY_3X_I`, `CI_STATUS`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
