# Brand-New Public Repository Task: `Moissanite-Labs/optimizer-conditioning-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6k-optimizer-conditioning-certs`
(target GitHub repo: `Moissanite-Labs/optimizer-conditioning-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **modern neural-network optimizer preconditioning and convergence theory: Newton–Schulz polar orthogonalization (Muon-style), Kronecker-factored preconditioning (Shampoo/K-FAC), Polyak Heavy-Ball vs Nesterov momentum (including exact non-convergence counterexamples!), and SignSGD/Lion descent bounds**:
1. **Exact-$\mathbb{Q}$ Newton–Schulz Odd-Polynomial Polar Orthogonalization Certificates:**
   - Certify exact rational polynomial iterations $X_{k+1} = p(X_k)$ for classic cubic ($p(x) = \frac{3}{2} x - \frac{1}{2} x^3$) and quintic ($p(x) = a x + b x^3 + c x^5$) odd polynomials applied to singular values $\sigma \in \mathbb{Q}_{>0}$ and exact rational factorized matrices $X_0 = U \Sigma V^\top$!
   - Certify exact basin of attraction ($\sigma \in (0, \sqrt{3})$ strictly contracts toward $1$ with exact rational Lyapunov error $e_{k+1} = 1 - p(\sigma)^2 = (1 - \sigma^2)^2 (1 + \sigma^2 / 4) \dots$ exact algebraic identity for cubic NS: $1 - (\frac{3}{2}s - \frac{1}{2}s^3)^2 = \frac{1}{4}(1 - s^2)^2 (4 - s^2)$ — check and prove the exact polynomial identity!), PLUS explicit **instability obstruction witness** at $\sigma_0 = 7/4 > \sqrt{3}$ where cubic Newton–Schulz blows up to $-\infty$!
2. **Exact-$\mathbb{Q}$ Kronecker-Factored Preconditioning (Shampoo / K-FAC) & Separability Obstruction Certificates:**
   - Certify exact Kronecker algebraic identities $(L \otimes R)^{-1} = L^{-1} \otimes R^{-1}$, $(L \otimes R) \operatorname{vec}(G) = \operatorname{vec}(R G L^\top)$, exact SPD preservation (exact rational LDL minors of $L, R > 0 \implies L \otimes R > 0$), and exact condition-number collapse $\kappa((L^{-1} \otimes R^{-1})(L \otimes R)) = 1$ on Kronecker-structured curvature!
   - Construct an explicit **honest non-separable curvature obstruction witness** (a valid SPD Hessian $H \in \mathbb{Q}^{4\times 4}$ that is NOT a single Kronecker product $L \otimes R$, certifying a strict lower bound on best-Kronecker-preconditioned condition number $\kappa > 1$ via exact nearest-Kronecker singular-value gap!).
3. **Exact-$\mathbb{Q}$ Momentum, Nesterov & Lessard–Recht–Packard Heavy-Ball Non-Convergence Counterexample Certificates:**
   - Certify exact spectral contraction factors on $L$-smooth $\mu$-strongly convex quadratics for GD ($\frac{\kappa-1}{\kappa+1}$), optimal Polyak Heavy-Ball ($\frac{\sqrt{\kappa}-1}{\sqrt{\kappa}+1}$), and exact rational Lyapunov/IQC dissipation inequalities for Nesterov Accelerated Gradient (`NAG`).
   - Certify the famous **Lessard–Recht–Packard exact rational Heavy-Ball counterexample**: an explicitly constructed $L$-smooth, $\mu$-strongly convex piecewise-quadratic 1D function $f(x)$ (`m = 1`, `L = 25`!) where optimal-quadratic Heavy-Ball ($\alpha = \frac{4}{(\sqrt{L}+\sqrt{m})^2} = 1/9$, $\beta = (\frac{\sqrt{L}-\sqrt{m}}{\sqrt{L}+\sqrt{m}})^2 = 4/9$) locks onto an **exact rational 3-cycle** $(x_0, x_1, x_2)$ with nonzero gradient and NEVER converges to $x^* = 0$!
   - **Floating-Point Failure Contrasts:** Construct explicit ill-conditioned Newton–Schulz ($bf16/fp32$ non-orthogonal drift & divergence near $\sigma \approx \sqrt{3}$) and Kronecker inversion contrasts vs exact-$\mathbb{Q}$.
4. **Bit-Exact C11/SIMD Fixed-Point Newton–Schulz & SignSGD/Lion Update Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a fixed-point (`int32`/`int64` Q-format) cubic Newton–Schulz step and fused Lion/SignSGD momentum-sign parameter-update kernel in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied matrix/parameter sizes (including non-SIMD-multiple sizes), and benchmark throughput & speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (out-of-basin $\sigma_0 > \sqrt{3}$ Newton–Schulz blowup, non-Kronecker-separable SPD Hessian floor, Lessard–Recht–Packard Heavy-Ball 3-cycle non-convergence, step-size $\alpha > 2/L$ GD divergence).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Newton-Schulz/Kronecker/Heavy-Ball-3cycle/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6K_OPTIMIZER_CONDITIONING_CERTS_DEC11.md`
