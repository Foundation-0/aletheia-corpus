# Exact Certificate & AVX-512F Verification Engine: `Moissanite-Labs/shampoo-kfac-kronecker-precond-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository:
- GitHub repo: **`Moissanite-Labs/shampoo-kfac-kronecker-precond-certs`** (create publicly under `Moissanite-Labs` with `gh repo create Moissanite-Labs/shampoo-kfac-kronecker-precond-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Shampoo, K-FAC, and Kronecker-factored second-order preconditioning"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/shampoo-kfac-kronecker-precond-certs`

## Core Mathematical & Systems Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Kronecker Algebra & Separable Preconditioning:**
   - Exact mixed-product identity $(A \otimes B)(C \otimes D) = (AC) \otimes (BD)$, exact Kronecker inverse $(A \otimes B)^{-1} = A^{-1} \otimes B^{-1}$ (cleared-denominator exact integer/rational verification over invertible $2\times 2$, $3\times 3$, and $4\times 4$ SPD blocks), exact trace & determinant identities $\operatorname{tr}(A \otimes B) = \operatorname{tr}(A)\operatorname{tr}(B)$, $\det(A \otimes B) = (\det A)^m (\det B)^n$, and exact vec-trick identity $(B^\top \otimes A)\operatorname{vec}(X) = \operatorname{vec}(A X B)$!
   - Exact K-FAC separable Fisher / Gauss–Newton exactness when activation covariance $A = \mathbb{E}[a a^\top]$ and backprop covariance $S = \mathbb{E}[g g^\top]$ are statistically independent, contrasted with **exact non-separable correlation obstruction** where $\mathbb{E}[(g \otimes a)(g \otimes a)^\top] \ne S \otimes A$ and K-FAC strictly misestimates curvature eigenvalues!
2. **Exact Shampoo Left/Right Preconditioner & Rational Matrix-Root Certificates:**
   - Exact Shampoo statistics $L_t = \epsilon I + \sum_{\tau \le t} G_\tau G_\tau^\top$ and $R_t = \epsilon I + \sum_{\tau \le t} G_\tau^\top G_\tau$, exact rationalized $p$-th root certificates ($M^4 = L_t$, $N^4 = R_t$ constructed via exact Pythagorean/rational eigendecompositions so $L_t^{-1/4}$ and $R_t^{-1/4}$ are EXACT `Fraction` matrices with zero rounding error!), and exact preconditioned update $\tilde{G} = L_t^{-1/4} G R_t^{-1/4}$!
   - Exact condition-number contraction witness ($\kappa(L^{-1/4} H R^{-1/4}) \ll \kappa(H)$ on anisotropic Kronecker quadratics) AND **exact damping-free singularity & rank-1 blowup obstruction** (when $\epsilon = 0$ and $\operatorname{rank}(G) < \min(m, n)$, $L_t$ and $R_t$ are singular and inverse roots diverge) plus **exact non-commuting Newton–Schulz / coupled inverse-root instability obstruction** when initial scaling violates spectral radius $< 2$!
3. **Exact `binary32` Loss-of-Symmetry / Condition-Number Catastrophe Witness:**
   - Construct exact ill-conditioned Kronecker blocks where `binary32` inversion loses symmetry or produces negative eigenvalues in the putative SPD preconditioner while the exact rational engine preserves strict positive-definiteness (`Sylvester` leading principal minors $> 0$).
4. **Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Native Verification Engine:**
   - Implement exact fixed-point / integer-scaled Kronecker vec-trick $A X B$ and damped coupled-iteration / preconditioner verification kernels in strict C11 with Scalar (auto-vectorization disabled via `-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of matrices, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `Moissanite-Labs/shampoo-kfac-kronecker-precond-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12T_SHAMPOO_KFAC_KRONECKER_PRECOND_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
