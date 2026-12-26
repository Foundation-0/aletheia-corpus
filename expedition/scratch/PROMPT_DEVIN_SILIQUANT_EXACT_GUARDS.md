# Autonomous Engineering Task: Exact Quantization & Conditioning Guards for `siliconcordat/siliquant`

You are an autonomous non-Claude ML/quantization systems engineer implementing a clean, production-ready, unit-tested Python module inside `siliconcordat/siliquant` that turns three newly proved exact-arithmetic quantization & conditioning theorems into concrete, zero-overhead drop-in guards.

## Strict Operational Rules
1. **Zero GPU / Low RAM (`MemAvailable < 1 GiB`):** CPU-only pure Python (`fractions.Fraction`, `int`, `math`, plus optional lightweight NumPy/PyTorch small-matrix checks `<= 32x32` using `< 250 MiB` RAM). Do NOT run `lake build`, do NOT load multi-GB LLM weights, do NOT invoke CUDA/GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **Do NOT touch shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, or `crystals/*.md`). Only write inside your clean clone `$HOME/.cache/aletheia-work/siliquant_exact_guards`, your own scratch directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards/`, and your final receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards_receipt.txt`.
3. **External Writing & Hygiene Gate:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` so the PR title, PR body, module docstrings, and any issue comment match Ahraz Arifuddin's crisp, technical, zero-hype prose (British spelling where natural, direct causal sentences, explicit scope limits).
   - Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - **ZERO** internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** `/home/<user>` host paths, **ZERO** secrets, **ZERO** AI vendor/model/CLI names, **ZERO** `Co-Authored-By` trailers in committed files, commits, or PR/issue bodies.
   - Always create PRs/comments via `--body-file - <<'EOF'` (never inline backtick strings).

## Primary Mathematical Sources on Disk (Read These Exact Receipts First!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_consolidation_receipt.txt` (and shipped PR `Moissanite-Labs/transverse-interp#26`)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt` (and shipped PR `Foundation-0/f0#96`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt` (and shipped PR `Foundation-0/f0#97`)

Read those 3 compact receipts (and inspect the exact verifier formulas inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml01_05_haynsworth_pcwsc/`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic/`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_budget/` as needed) so every single constant, boundary condition, and obstruction matches the proved theorems with 0 formula drift.

## Step-by-Step Execution Plan
1. **Inspect `siliconcordat/siliquant` (SOP-9 First!):**
   - Clone `https://github.com/siliconcordat/siliquant.git` into `$HOME/.cache/aletheia-work/siliquant_exact_guards`.
   - Check `git branch -a`, `gh pr list --repo siliconcordat/siliquant --state open`, and `gh issue list --repo siliconcordat/siliquant --state open` so you fit cleanly into the repo's package structure, conventions, test runner, and CI workflows without conflicting with any open PR.
   - Check `gh api repos/siliconcordat/siliquant/code-scanning/default-setup --jq .state 2>/dev/null || true` (do not touch workflows unless required).
2. **Design & Implement Clean Drop-In Exact Guards Module:**
   - Place the module cleanly inside the existing package (e.g., `siliquant/exact_guards.py` or matching the repo's exact source layout, exported cleanly where appropriate without breaking any existing public API or test).
   - Implement **4 pure, deterministic, typed exact-arithmetic / float-compatible guard primitives** with clear docstrings and explicit scope/obstruction notes:
     1. **Bit-Aware Optimal PC-WSC Damping & Block-Anisotropic Regime Selector:**
        - `optimal_pcwsc_damping(a_max, bits, scale_s)`: exact optimal isotropic damping $a^*(b) = A_{\max}^2 / (3 \cdot 4^b s)$ (supporting both exact `Fraction` and `float`) + `pcwsc_excess_risk(eigs, a, a_star, scale_s)` implementing $\sum_i \frac{s \lambda_i^2 (a - a^*)^2}{(\lambda_i + a)^2(\lambda_i + a^*)}$.
        - `block_anisotropic_beats_isotropic(l_min, u_max, m_min, L_max, t)`: exact regime criterion $u(m+t) < \ell(L+t)$ separating when block-anisotropic damping beats isotropic PC-WSC (explicitly documenting that universal block dominance is false when $u(m+t) \ge \ell(L+t)$).
        - `woodbury_tikhonov_bound(a, gamma)`: exact worst-case spectral amplification ceiling $(1-\gamma)^2 a / 4$.
     2. **Sub-Byte & IEEE Wilkinson PSD Ejection-Radius Guard + Per-Rival Logit-Margin Box:**
        - Format table covering all 7 proved float formats (`FP4_E2M1`, `FP8_E5M2`, `FP8_E4M3`, `BF16`, `FP16`, `FP32`, `FP64`) plus uniform integer formats (`INT2`, `INT3`, `INT4`), exposing exact critical perturbation radius $d^*$, critical condition number $\kappa^*$, and minimum isotropic diagonal shift $a_{\min}$ needed to keep a symmetric Hessian / Gram matrix strictly positive-definite after storage rounding.
        - `logit_margin_uncertainty_box(x, delta_i, delta_j)`: exact sharp per-rival margin perturbation radius $B = \sum_k |x_k|(\delta_{ik} + \delta_{jk})$ + `margin_sign_safe(margin, x, delta_i, delta_j)` returning whether argmax flip is strictly impossible under coordinatewise quantization noise.
     3. **Exact Weighted Simplex DP Mixed-Precision Bit Allocator:**
        - `allocate_mixed_precision_dp(weights, sensitivities, budget, bit_menu)`: exact integer-weight DP allocator minimizing $\sum_i c_i 4^{-b_i}$ subject to exact $\sum_i w_i b_i \le T$ (`0` overflow guarantee!), returning optimal bit vector, exact cost, slack, and the sharp discrete-vs-continuous ratio envelope $1 \le F_d/F_c < 4^{\max(g_i)}$ where $g_i$ are menu gaps.
     4. **Exact Aligned Fixed-Point / Microscaled Accumulator Bit-Width Guard:**
        - `aligned_accumulator_width(mantissa_bits, exponents)`: exact $B = \operatorname{bit\_length}((2^b - 1)\sum_i 2^{e_i - \min e}) = b + f + g$ ($0 \le g \le \lceil \log_2 k \rceil$) guaranteeing zero overflow/bit loss in aligned unsigned microscaled accumulation, plus `snf_input_precision_bits(diag_2vals, target_bits)` computing exact $r_i = \max(0, L - f_i)$ and $r = \min_i r_i$ for full-column-rank integer linear operators.
3. **Comprehensive Verification Suite (Zero Bare `assert`s in Standalone Verifier!):**
   - Add unit tests matching the repo's existing test suite (e.g., `tests/test_exact_guards.py`) testing:
     - Exact rational identities against `fractions.Fraction` / `int` (`0` tolerance drift).
     - Adversarial counterexamples / negative controls:
       - Block-anisotropic damping failing outside $u(m+t) < \ell(L+t)$ and winning inside it.
       - `FP4_E2M1` and `INT4` matrices losing positive-definiteness under storage rounding without shift vs `0` PSD failures once shifted above `wilkinson_psd_guard`.
       - Nearest-rounding mixed-precision allocation overflowing budget while `allocate_mixed_precision_dp` guarantees `0` overflow and strictly lower distortion than uniform allocation.
       - Aligned accumulator overflow when using naive `b + f` bits vs `0` overflow with `aligned_accumulator_width`.
   - Also write a standalone zero-bare-assert verification script (e.g., in `scripts/verify_exact_guards.py` or in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards/verify_exact_guards.py`) and run **3x `-I` parity** (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) using `$HOME/.venvs/aletheia-gpu/bin/python3` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) AND run the repo's existing test suite (`pytest`) to confirm ZERO regressions!
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan <file>` on every new/modified Python file (`0` findings, `PASS`).
4. **Ship Branch & Open PR on `siliconcordat/siliquant`:**
   - Create a clean branch (e.g., `feat/exact-quantization-guards`), commit cleanly as `Ahraz Arifuddin <shahid@askaconsult.com>`, push to `origin`, and open a PR with an `apros`-polished description citing the exact proved formulas, test counts, and explicit scope boundaries (`--body-file - <<'EOF'`).
   - Wait for hosted GitHub Actions CI (`gh pr checks --watch` or bounded check) and verify all checks PASS (fix any lint/CI issue cleanly if needed!).
   - If `siliconcordat/siliquant` has an open Breakthrough Tracker issue, post a brief `apros` comment linking the new PR.
   - Remove `$HOME/.cache/aletheia-work/siliquant_exact_guards` after push + CI confirmation (`CLEANUP_OK=YES`).
5. **Write Final Receipt (`<=22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/siliquant_exact_guards_receipt.txt`:**
   Include: `VERDICT`, `PR_URL`, `COMMIT_SHA`, `TRACKER_URL`, `MODULE_PATH`, `TEST_COUNTS`, `PYTEST_STATUS`, `VERIFY_3X_I`, `CI_STATUS`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
