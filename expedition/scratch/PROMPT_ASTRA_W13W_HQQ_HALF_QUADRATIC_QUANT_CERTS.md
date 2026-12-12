# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/hqq-half-quadratic-quant-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for exact Half-Quadratic Quantization (HQQ) calibration-free $\ell_p$/$\ell_1$-shrinkage zero-point & scale optimization certificates and bit-exact SIMD kernels:
- GitHub repo: **`Moissanite-Labs/hqq-half-quadratic-quant-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/hqq-half-quadratic-quant-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Half-Quadratic Quantization (HQQ), L1/median vs L2 zero-point outlier invariance, and monotone proximal splitting"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/hqq-half-quadratic-quant-certs`

## Core ML Calibration-Free Quantization Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact $\ell_1$/Median vs $\ell_2$/Mean Zero-Point Outlier Separation Theorem:**
   - For a weight group $w \in \mathbb{Q}^n$ quantized to integer codes $q \in \{0, \dots, 2^b - 1\}^n$ with dequantization $\hat{w}_i(z, s) = s (q_i - z)$, prove:
     - Exact $\ell_2$ optimality condition: $z_{\ell_2}^* = \frac{1}{n} \sum_{i=1}^n (q_i - w_i / s)$, where a single outlier weight $w_1 = M$ shifts $z_{\ell_2}^*$ by $-M/(n s)$, corrupting ALL $n-1$ inlier dequantized weights by $\Theta(M/n)$!
     - Exact $\ell_1$ optimality condition: $z_{\ell_1}^* \in \operatorname{median}_i(q_i - w_i / s)$, proving exact **100% Outlier Magnitude Invariance** — moving any strictly minority subset ($< n/2$ entries) of weights to arbitrarily large $M$ leaves $z_{\ell_1}^*$ and EVERY inlier reconstruction error **IDENTICALLY UNCHANGED**!
   - Construct explicit exact rational weight-block witnesses proving where $\ell_1$-optimal HQQ achieves `0` error on $n-1$ inliers (and strictly smaller trimmed/Huber loss) while $\ell_2$ zero-point suffers unbounded linear error blowup!
2. **Exact Half-Quadratic Proximal Splitting Monotonicity & Shrinkage Fixed-Point Laws:**
   - Exact half-quadratic augmented objective $L_\beta(z, e) = \sum_i \psi(e_i) + \frac{\beta}{2} \sum_i (w_i - s(q_i - z) - e_i)^2$ with exact soft-thresholding shrinkage $e_i^+ = \operatorname{shrink}_\lambda(r_i) = \operatorname{sign}(r_i) \max(|r_i| - \lambda, 0)$ ($\lambda = 1/\beta$) and exact closed-form $z$-update $z^+ = \frac{1}{n}\sum_i (q_i - (w_i - e_i^+)/s)$:
     - Prove exact **Strict Alternating Descent Identity** $L_\beta(z^{t+1}, e^{t+1}) \le L_\beta(z^t, e^t)$ with exact quadratic descent margin $\frac{n \beta s^2}{2} (z^{t+1} - z^t)^2 \ge 0$ at every rational iteration!
     - Exact **Over-Relaxed Penalty Obstruction**: construct an explicit witness proving why $\beta \to 0$ ($\lambda \to \infty$) collapses soft-thresholding to $e = 0$ (reverting to naive outlier-corrupted $\ell_2$ mean!) whereas $\beta \to \infty$ freezes the alternating step size!
   - Exact **4-Bit / 2-Bit Group Metadata Accounting**: prove exact rational bits-per-weight $\mathrm{bpw}(b, G) = b + \frac{32}{G}$ (`4.5` bpw at `b=4, G=64`; `2.5` bpw at `b=2, G=64`) and double-quantized metadata reduction!
3. **Exact `binary16` Zero-Point / Scale Shift Drift Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate an explicit `binary16` rounding witness where storing $(z^*, s^*)$ in `binary16` reverses the ordering of two adjacent quantization buckets or degrades HQQ reconstruction error relative to exact rational storage.
   - Implement exact packed 4-bit (2 codes per byte) HQQ dequantize-and-dot (`x · s*(q - z)`) and exact scaled-integer soft-thresholding / half-quadratic residual update kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of weight groups, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/hqq-half-quadratic-quant-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13W_HQQ_HALF_QUADRATIC_QUANT_CERTS_DEC12.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
