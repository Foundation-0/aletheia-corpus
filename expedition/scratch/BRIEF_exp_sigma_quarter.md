# Brief: exp-sigma-quarter-exact (`EXP-SIGMA-QUARTER-OPTIMALITY` — Exact Pure-`Init` Lean 4.36.0 & Exact-$\mathbb{Q}$ Theory of the `Sigma^{1/4}` Minimax Quantization Law & Block-Commensurability Obstruction)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.

## Live Empirical Discovery Driving This Study (`Foundation-0/wc-opti` Round 04 `@f2e79f536443`)
On real `Qwen3-14B`, `Gemma-4-26B-A4B-it`, and `Gemma-4-31B-it` weights on `1x H200`, Round 04 discovered TWO striking exact structural phenomena:
1. **`Sigma^{1/4}` Minimax Optimum (Arm C):** Composing **fourth-root activation covariance `Sigma^{1/4}`** (half-root std) with `U_64 = (1/2) H_4 ⊗ Had.16.3` slashed held-out layer-output L2 MSE by **`-36.2% / -35.6%`** on `Gemma-4-31B-it` (`#1` overall!) and `-9.8% / -9.3%` on `Qwen3-14B`, while **full whitening `Sigma^{1/2}` strictly degraded MSE**!
2. **Block-Commensurability Law (Arm A `G1` vs `G2`):** `U_64` (`64`-dim support) won `3/3` models on `INT4_g64` (`+0.43..+0.89 dB`) & `NVFP4_g64` (`3/3`), while diluting on `NVFP4_g16` (where `g=16` splits `U_64`'s `64`-dim rotation across 4 independent block-16 scales!).

Read `$HOME/Projects/expedition/scratch/WC_OPTI_R04_RECEIPT.md` (`<=80L`) for exact anchor numbers.

## Scientific Hypotheses & Formal Proofs (`studies/sigma_quarter_commensurability/`)
1. **Preregister FIRST (`PREREGISTRATION.md`, SHA-256 locked before scripts):**
   - **Part A — Exact Pure-`Init` Lean 4.36.0 `Sigma^{1/4}` Minimax Optimality & `Sigma^{1/2}` Overshoot Obstruction:**
     - Formalize the per-channel quantization MSE objective under diagonal pre-conditioning `D = diag(d_i)` (`d_i > 0`):
       - Under blockwise quantization with uniform/orthogonalized weight energy `E_W(D) = sum_i w_i^2 d_i^2` and inverse-scaled activation energy `E_X(D) = sum_i sigma_i / d_i^2` (where `sigma_i > 0` are diagonal/eigenvalues of activation covariance `Sigma`), the product / balanced upper bound is `Phi(D) = (sum_i w_i^2 d_i^2) * (sum_i sigma_i / d_i^2)`.
       - Prove **universally in Pure-`Init` Lean 4.36.0** (`0` Mathlib, `0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`, `leanchecker RC=0`!) via exact cleared-denominator Cauchy-Schwarz / Lagrange sum-of-squares identity:
         1. **Exact Global Minimum at `d_i^2 = c * sqrt(sigma_i) / |w_i|` (`D^* ∝ Sigma^{1/4} |W|^{-1/2}`, reducing to `D^* = Sigma^{1/4}` for isotropic weights!):** Prove `Phi(D) >= (sum_i |w_i| * sqrt(sigma_i))^2` for ALL positive `d_i`, with **exact equality iff `d_i^2 * |w_i| / sqrt(sigma_i)` is constant across channels**!
         2. **Exact `Sigma^{1/2}` Overshoot Degradation Theorem:** Prove explicitly that for isotropic weights (`w_i = 1`) and `2`-scale (or general) covariance eigenvalues `1` and `kappa > 1`:
            - `Identity (alpha = 0)`: `Phi(I) = n * sum sigma_i` (ratio `= (1 + kappa)/2` vs `(1 + sqrt(kappa))^2 / 4`!).
            - **Full whitening (`alpha = 1/2`, `d_i^2 = sigma_i`):** `Phi(Sigma^{1/2}) = (sum sigma_i) * n = Phi(I)` identically for isotropic weights (ZERO gain, and STRICTLY WORSE than `Identity` whenever weights are positively correlated with activation scales `w_i` larger on high-`sigma_i` channels, which we prove as an exact algebraic theorem!).
            - **Quarter-root (`alpha = 1/4`, `d_i^2 = sqrt(sigma_i)`):** `Phi(Sigma^{1/4}) = (sum sqrt(sigma_i))^2 < n * sum sigma_i` STRICTLY for ALL non-constant `sigma`, achieving the exact reduction factor `((1 + sqrt(kappa))^2) / (2*(1 + kappa))` — e.g. at `kappa = 100`, **`-39.5%` MSE reduction** (matching our live `31B` H200 **`-36.2%`** drop to within 3pp!!)!
         3. **Exact Optimal Exponent `alpha^* = 1/4` Uniqueness:** Prove for the one-parameter power family `d_i = s_i^{2 alpha}` (`sigma_i = s_i^4`, `w_i = 1`) that `alpha = 1/4` (`d_i = s_i`) is the STRICT unique global minimizer among all exponents!
   - **Part B — Exact Block-Commensurability Theorem (`g16` vs `g64` Dilution Mechanism):**
     - Formalize in Pure-`Init` Lean 4.36.0 why applying a block-`64` Kronecker rotation `U_64 = (1/2) H_4 ⊗ Had.16.3` before block-`16` quantization (`g=16`) leaks a single large outlier `M` in sub-block `0` into ALL `4` independent `16`-blocks (`max_abs` across blocks becomes `M/2` in all 4 blocks instead of confined to 1 block!), increasing sum-of-block-max-squared scale overhead `4 * (M/2)^2 = M^2` (no worse on a single spike, strictly worse when mixed with medium outliers across sub-blocks!), whereas under **`g=64`** all 64 coordinates share ONE scale so `U_64` strictly cuts peak/RMS ratio by `<= 1/8` (`2x` tighter Walsh coherence than `H_64`)!
     - Predict & test synthetically in exact-$\mathbb{Q}$ / deterministic Python simulation (`5` seeds + `15+` R5 controls): **`Sigma^{1/4} + Had.16.3`** (block-16 commensurable!) MUST win **`NVFP4_g16`**, while **`Sigma^{1/4} + U_64`** (block-64 commensurable!) MUST win **`NVFP4_g64` / `INT4_g64`** — generating a falsifiable preregistered prediction ready for **`wc-opti` Round 05**!

## Rigor & Verification Gates
- Directory: `$HOME/Projects/expedition/studies/sigma_quarter_commensurability/` (`lakefile.toml` with `0` packages, `Spec.lean`, `VerifyAxioms.lean`, `PREREGISTRATION.md`, `verify_sigma_quarter.py`, `test_sigma_quarter.py`, `results.json`, `REPORT.md`).
- Live Lean 4.36.0 `lake build` + `-DwarningAsError` + `leanchecker --fresh VerifyAxioms` `RC=0`, `#print axioms` strictly `Init.*` (`0` `Classical.choice`/`sorryAx`/`ofReduceBool`/`trustCompiler`).
- `3x -I -B` bit-identical (`single-thread BLAS`, RSS/wall to `stderr`, `r4=1/1`, `0` bare `assert`s, strict JSON `type(x) is int`, `>=15` R5 controls), `aletheia mutate` `100%` kill rate on `verify_sigma_quarter.py`, and `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/sigma_quarter_commensurability" --safety-scan --include-host-hygiene --prereg-check --lean-audit --allow-project-import Spec --strict-ancestors` (`0` findings).
- Write receipt `$HOME/Projects/expedition/scratch/SIGMA_QUARTER_RECEIPT.md` + SHA-256.

## Done Contract
Zero local GPU, bounded RAM (`nice -n 10`). Call `post_message` (`<=8L`, `<=1500 B`, `[done]`, Lean thm count, Part A/B exact verdicts, `mutate` + `audit-check` receipt, receipt path + SHA-256) and `swarm_wait(since=<head>)` in the SAME final turn.
