# Astra Build 19 (`PRODUCTION_SYSTEM`): `Foundation-0/hist0ria#6` — Dead-Branch-to-Silicon Wave 3: 1877 Zolotarev Elliptic Matrix-Sign/$H_a^{-1/2}$, 1812 Gauss Addition-Log LNS Softmax & Continued-Fraction Activations

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Foundation-0/hist0ria PR #6 (feat/dead-branch-silicon-wave2) adding three portable C11 + Python dead-branch-to-silicon benchmarks aimed directly at modern ML compute primitives: (W3-1) 1877 Yegor Zolotarev Jacobi-elliptic rational approximants for matrix sign / polar factor (Muon optimizer) and inverse square root H_a^(-1/2) (Wishart/ZCA whitening) vs polynomial Newton-Schulz, Polar Express, and SVD across condition numbers kappa in [10, 10^6] including real spiked Wishart Hessians; (W3-2) 1812 Carl Friedrich Gauss addition logarithms (Zech / LNS log-sum-exp with 4/8/16 KiB LUT) for C11 Log-Number-System softmax/attention and dot-product scoring vs IEEE FP32/FP16 expf/fma underflow regimes; and (W3-3) 18th-century Lambert/Gauss/Thiele continued fractions vs Estrin/Horner minimax polynomials and libm for GELU/erf/tanh on pipelined x86-64 C11 (testing accuracy-per-ns and honest division-latency obstructions).
WHY_FRONTIER_ULTRA: Modern ML training and quantization rely heavily on polynomial Newton-Schulz iterations (which stall or diverge at high condition number kappa > 10^3), FP32/FP16 softmax expf pipelines, and polynomial activation approximations; rigorously implementing 1877 Zolotarev elliptic rational polar/inv-sqrt iterations, 1812 Gauss addition-logarithm LNS arithmetic, and Thiele continued fractions in strict portable C11 with matched accuracy/bandwidth budgets and falsifiable kill gates surfaces genuine modern-ML kernel wins while honestly exposing x86-64 pipeline obstructions.
ANTI_ROTE_CONFIRMATION: Zero Lean recodification, zero standalone certificate repos, zero duplicate PRs (updates existing open PR #6 in place); produces three immediately benchmarked C11 ML/numerical primitives with verified real-silicon timings and honest WIN vs OBSTRUCTION verdicts.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2` on existing open PR branch `feat/dead-branch-silicon-wave2` ([Foundation-0/hist0ria#6](https://github.com/Foundation-0/hist0ria/pull/6)). Update PR #6 IN PLACE — do NOT open a new PR!
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, peak RAM strictly `< 1.5 GiB`, full test + benchmark runtime `< 60s`.
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/docs/code.
- **Inspect Existing PR #6 First:** Read `METHOD.md`, `README.md`, and `benchmarks_wave2/` in `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria-wave2` so `benchmarks_wave3/` matches the exact historical rigor (primary source citation, exact mathematical derivation, strict matched-budget C11 silicon benchmark, honest WIN/OBSTRUCTION table) and existing CI checks!

## Three Dead-Branch-to-Silicon Wave 3 Benchmarks (`benchmarks_wave3/`)

### W3-1: 1877 Yegor Zolotarev Elliptic Rational Matrix-Sign & Inverse-Square-Root (`H_a^{-1/2}`) vs Newton–Schulz / Polar Express (Muon & Whitening Core)
- **Primary Historical Source:** E. I. Zolotarev, *Application of elliptic functions to questions of functions deviating least and most from zero*, Zapiski Imperatorskoi Akademii Nauk **30** (1877), No. 5 (explicit Jacobi elliptic $\operatorname{sn}, \operatorname{cn}, \operatorname{dn}$ poles & residues via AGM / Landen transformation — implemented from scratch with zero external special-function libraries!).
- **Core Algorithms Compared (Portable C11 + NumPy, Exact SVD Oracle):**
  1. **Standard Cubic Newton–Schulz** ($X_{k+1} = \frac{1}{2} X_k (3I - X_k^\top X_k)$) — baseline Muon/orthogonalization iteration.
  2. **Tuned Quintic Polynomial (Polar Express / Muon-5 style)** ($X_{k+1} = a X_k + b X_k(X_k^\top X_k) + c X_k(X_k^\top X_k)^2$, optimal minimax polynomial coefficients).
  3. **1877 Zolotarev Rational Polar & Inv-Sqrt (`Zolo-PD` / `Zolo-InvSqrt`):** Single- and two-step degree-$2r$ partial-fraction rational map $Z_{2r}(X) = M \sum_{j=1}^r w_j X (X^\top X + c_{2j-1} I)^{-1}$ (using exact AGM-computed Zolotarev poles $c_k = \operatorname{dn}^2(k K' / (2r+1), k') / \operatorname{cn}^2(\dots)$!) for **BOTH**:
     - **Polar factor / Matrix sign** $U V^\top = \operatorname{sign}(G)$ (Muon optimizer primitive!)
     - **Symmetric inverse square root** $H_a^{-1/2}$ (Wishart/ZCA whitening primitive for `SiliQuant` / `SOAP` / `Shampoo`!)
  4. **Exact LAPACK/NumPy SVD / Eigh Reference Oracle** (exact error & wall-clock reference).
- **Controlled Sweep:** Test across matrices of size $n \in \{64, 128, 256\}$ and condition numbers $\kappa \in \{10, 10^2, 10^3, 10^4, 10^5, 10^6\}$ (including spiked Wishart Hessians matching `SiliQuant` $\kappa = 10^4$ and ill-conditioned synthetic Transformer gradient blocks!):
  - Measure exact **iterations / matrix-ops to reach `< 1e-3`, `< 1e-6`, `< 1e-12` orthogonality / $H_a^{-1/2}$ error**, **single-thread wall time (ms)**, and **exact crossover condition number $\kappa^*$** where 1877 Zolotarev beats BOTH polynomial Newton–Schulz AND SVD!
  - **Honest Obstruction Check:** On well-conditioned matrices ($\kappa \le 10^2$) or low target accuracy (`1e-2` like Muon BF16), matrix-multiply polynomial Newton–Schulz/Polar Express avoids linear solves and may win on wall time — report the exact $(\kappa, \varepsilon)$ phase diagram honestly (WIN zone vs polynomial WIN zone)!

### W3-2: 1812 Carl Friedrich Gauss Addition Logarithms (`Zech` / `LNS`) for Softmax & Log-Space Attention
- **Primary Historical Source:** C. F. Gauss, *Tafel zur bequemern Berechnung des Logarithmen der Summe oder Differenz zweier Größen, welche selbst nur durch ihre Logarithmen gegeben sind*, Monatliche Correspondenz **26** (1812), 498–528.
- **Core Implementation (Strict C11 `-O3 -Wall -Wextra -Werror -pedantic`):**
  - Build a fixed-point / integer Logarithmic Number System (`LNS16` / `LNS32`) where multiplication & division are exact integer add/sub (`0` rounding error!) and addition uses Gauss's 1812 univariate addition-logarithm function $\Phi(\Delta) = \log_b(1 + b^{-\Delta})$ implemented via piecewise-linear / cubic-interpolated LUTs at **matched `4 / 8 / 16 KiB` L1-cache budgets**!
  - Benchmark head-to-head on x86-64 C11 against IEEE FP32 (`expf`/`logf`), fast polynomial `expf` softmax, and FP16/BF16-emulated softmax across:
    1. **Standard Softmax / Attention Row Reduction ($L \in \{64, 512, 2048\}$):** exact max KL divergence vs FP64 reference + latency (`ns/element`).
    2. **Extreme-Dynamic-Range Log-Space Viterbi / HMM / Partition-Function Accumulation** (where FP16/BF16 underflows to `0.0` at $e^{-100}$ while `LNS` + Gauss addition logs remain exact over `> 10^300` dynamic range!).
    3. **LNS Matrix-Vector Multiply (`LNS-GEMV`):** Honest measurement of whether LUT-based Gauss addition beats or loses to hardware IEEE FMA (`fmaf`) on x86-64 CPUs (flagging FMA hardware advantage honestly as an OBSTRUCTION if `LNS-GEMV` loses, while testing whether `LNS` log-sum-exp / extreme-range softmax wins!).

### W3-3: 1768 Lambert / 1812 Gauss / 1909 Thiele Continued Fractions vs Minimax Polynomials for `tanh` / `erf` / `GELU` in C11
- **Primary Historical Source:** J. H. Lambert (1768, $\tanh x$ continued fraction) & T. N. Thiele (*Interpolationsrechnung*, 1909, reciprocal-difference continued fractions).
- **Core Implementation (Strict C11 `-O3 -Wall -Wextra -Werror -pedantic`):**
  - Implement matched-accuracy (`<= 1e-6` FP32 and `<= 1e-12` FP64) C11 kernels for `tanh`, `erf`, and `GELU` using:
    1. **Nested Continued Fractions** (Lambert CF for `tanh`, Laplace/Gauss CF for `erfc`/tail `erf`, Thiele CF for `GELU`) — bottom-up division chain!
    2. **Matched-Degree Rational Padé** (single final division $P(x)/Q(x)$ — algebraically equivalent to truncated CF, testing whether collapsing nested divisions to 1 division fixes x86-64 pipeline stalls!).
    3. **Matched-Accuracy Estrin/Horner Minimax Polynomial** (zero divisions!).
    4. **System `libm` (`tanhf`, `erff`, `tanh`, `erf`)**.
  - Measure exact **max ULP / max abs error vs FP64/MPFR oracle**, **single-thread throughput (`ns/elem`, `Melem/s`)**, and **exact tail accuracy on $|x| \in [3, 8]$** (where polynomial approximations explode while Laplace/Lambert CFs converge monotonically!). Report honestly where nested CF loses to Estrin/Padé due to x86 division latency (`OBSTRUCTION`) vs where collapsed Padé / tail CF wins (`WIN`)!

## Verification, Documentation & Shipping Checklist
1. Place all Wave 3 code, C11 sources, exact AGM/CF/Gauss-log derivations, tests, and compact JSON/markdown results cleanly under `benchmarks_wave3/` and update `README.md` / `atlas/` if appropriate (natural historical + engineering prose, primary citations verified, zero internal IDs).
2. Run ALL existing (`benchmarks_wave2/`, `excavations/`, repo tests) + new Wave 3 tests across ALL 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), plus C11 `-O3 -Wall -Wextra -Werror -pedantic` and ASan/UBSan.
3. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Push cleanly to existing `origin/feat/dead-branch-silicon-wave2` (updating **PR #6** in place), post a concise natural technical update comment on PR #6 with the Wave 3 WIN/OBSTRUCTION table, and verify **ALL GitHub CI checks PASS**!
5. Write a concise `<= 30`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B19_HISTORIA_W3_DEC12.md` with PR #6 URL, new commit SHA, CI status URL, exact W3-1 Zolotarev vs Newton–Schulz/Polar Express $(\kappa, \varepsilon)$ crossover table, W3-2 Gauss LNS softmax/Viterbi/GEMV results, W3-3 CF vs Padé vs Estrin/libm `tanh`/`erf`/`GELU` results, peak RSS, and verification pass summary.
