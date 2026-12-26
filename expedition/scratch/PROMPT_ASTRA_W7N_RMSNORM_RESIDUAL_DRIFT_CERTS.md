# Brand-New Public Repository Task: `Moissanite-Labs/rmsnorm-residual-drift-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w7n-rmsnorm-residual-drift-certs`
(target GitHub repo: `Moissanite-Labs/rmsnorm-residual-drift-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **RMSNorm, LayerNorm, Sandwich Post-Norm, QK-Norm, Weight-Fold Absorption & Residual-Stream Variance/Outlier Obstructions**:

1. **Exact-$\mathbb{Q}$ RMSNorm / LayerNorm Scale-Invariance, Shift-Invariance & Weight-Fold Equivalence Certificates:**
   - Using rational Pythagorean-norm vectors ($x \in \mathbb{Q}^d$ with exact rational $\operatorname{RMS}(x) = \sqrt{\frac{1}{d}\sum_i x_i^2 + \varepsilon} \in \mathbb{Q}_{>0}$ and exact rational $\sigma(x) \in \mathbb{Q}_{>0}$!), certify exact rational identities:
     - **RMSNorm positive-homogeneity** ($\operatorname{RMSNorm}(\alpha x; \varepsilon=0) = \operatorname{RMSNorm}(x; \varepsilon=0)$ for $\alpha > 0$) and **LayerNorm affine shift+scale invariance** ($\operatorname{LN}(\alpha x + \beta \mathbf{1}; \varepsilon=0) = \operatorname{LN}(x; \varepsilon=0)$) alongside exact **non-zero $\varepsilon$ damping shrinkage**!
     - **Exact RMSNorm-to-Linear Weight-Folding Absorption**: $W (\gamma \odot \hat{x}) = (W \operatorname{diag}(\gamma)) \hat{x}$ with zero residual over $\mathbb{Q}$, AND **Exact LayerNorm Mean-Subtraction Projection Absorption** ($W(I - \frac{1}{d}\mathbf{1}\mathbf{1}^\top)\operatorname{diag}(\gamma)$) with exact orthogonal-complement rank loss ($1$-dim nullspace $\operatorname{span}(\mathbf{1})$!).
     - **Exact Sandwich Post-Norm & QK-Norm Bounding**: certify exact squared norm clamping $\|\operatorname{RMSNorm}(x)\|_2^2 = d$ (at $\varepsilon = 0$) and exact Cauchy–Schwarz attention-logit cap $|q^\top k| / \sqrt{d_h} \le \sqrt{d_h}$ under QK-RMSNorm (preventing attention-logit explosion!).
2. **Exact-$\mathbb{Q}$ Pre-Norm vs Post-Norm Residual Stream & SmoothQuant Migration Certificates:**
   - Certify exact rational **Pre-Norm Depth-$L$ Residual Variance Growth** ($V_L = V_0 + \sum_{\ell=1}^L \sigma_\ell^2$ on orthogonal residual updates) vs **Scaled Residual ($1/\sqrt{L}$ / Sandwich Post-Norm)** exact bounded variance!
   - Certify exact **SmoothQuant Channel-Scaling Migration Identity** $(X \operatorname{diag}(s)^{-1})(\operatorname{diag}(s) W) = X W$ over $\mathbb{Q}$ with exact dynamic-range equalization reducing worst-case INT8 channel quantization error by an exact certified ratio!
3. **Obstruction & Floating-Point Failure Contrasts:**
   - Construct explicit adversarial failure witnesses: (a) **Naive Single-Pass Textbook Variance Cancellation** ($\frac{1}{d}\sum x_i^2 - \bar{x}^2$ going strictly **negative** in `binary32`/`bf16` when $\bar{x} = 10^4, \delta = 10^{-2}$ causing `sqrt(negative) = NaN` vs exact Welford / shifted $\frac{1}{d}\sum (x_i - \bar{x})^2$!), (b) **Zero-Input $\varepsilon = 0$ `0/0` Division-by-Zero Obstruction**, (c) **Uncentered RMSNorm Constant-Offset Sensitivity Obstruction** (showing RMSNorm is NOT shift-invariant: adding $c\mathbf{1}$ collapses all feature contrast to $\mathbf{1}$!), and (d) **Unfolded High-$\gamma$ Outlier Blowup** (demonstrating how a `100×` $\gamma_j$ outlier channel explodes INT8 activation quantization error before folding, cured completely by folding $\gamma$ into $W$!).
4. **Bit-Exact C11/SIMD Exact Integer Variance/Mean-Square, Shifted-Variance & Folded-Linear Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact `int64` shifted sum-of-squares ($\sum (x_i - x_0)^2$ immune to cancellation!), RMS-scale verification, and SmoothQuant-migrated integer projection kernel.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied hidden dimensions and batch sizes, with throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses for every failure class above.
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, RMSNorm/LN/QK-Norm/SmoothQuant/negative-variance-NaN highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W7N_RMSNORM_RESIDUAL_DRIFT_CERTS_DEC11.md`
