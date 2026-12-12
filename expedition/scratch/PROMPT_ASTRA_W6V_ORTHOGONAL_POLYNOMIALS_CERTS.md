# Brand-New Public Repository Task: `Foundation-0/orthogonal-polynomials-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6v-orthogonal-polynomials-certs`
(target GitHub repo: `Foundation-0/orthogonal-polynomials-certs`, license: **Apache-2.0**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **Orthogonal Polynomials, Three-Term Recurrences, Christoffel–Darboux Identities, Favard Hankel Positivity & Exact Gaussian Quadrature**:

1. **Exact-$\mathbb{Q}$ Classical Orthogonal Polynomial Families & Favard/Hankel Certificates:**
   - Certify exact rational three-term recurrences ($P_{n+1}(x) = (\alpha_n x + \beta_n) P_n(x) - \gamma_n P_{n-1}(x)$), exact squared norms, and exact Gram orthogonality matrices ($\langle P_i, P_j \rangle = \|P_i\|^2 \delta_{ij}$) over $\mathbb{Q}$ for Legendre, Chebyshev ($T_n, U_n$), Hermite ($H_n, He_n$), Laguerre ($L_n$), and rational-parameter Jacobi ($P_n^{(\alpha,\beta)}$) families.
   - Certify exact Favard's theorem & positive-definiteness of moment Hankel matrices $H_n = (\mu_{i+j})_{0 \le i,j \le n}$ ($\det H_n > 0$ via exact Fraction-free Bareiss / exact $\mathbb{Q}$ LDL$^\top$) alongside an explicit negative-measure / indefinite-Hankel obstruction witness.
2. **Exact-$\mathbb{Q}$ Christoffel–Darboux, Golub–Welsch Jacobi Interlacing & Exact Gaussian Quadrature:**
   - Certify the exact algebraic **Christoffel–Darboux identity** $\sum_{k=0}^n \frac{p_k(x) p_k(y)}{h_k} = \frac{k_n}{k_{n+1} h_n} \frac{p_{n+1}(x)p_n(y) - p_n(x)p_{n+1}(y)}{x - y}$ and its confluent $y \to x$ positivity form over $\mathbb{Q}$.
   - Certify exact Sturm-sequence root interlacing of $P_n$ and $P_{n+1}$ on rational Golub–Welsch tridiagonal Jacobi matrices, and certify exact rational Gauss / Gauss–Lobatto / discrete Chebyshev–Hahn quadrature exactness on all polynomials of degree $\le 2n - 1$, paired with exact degree-$2n$ error witnesses ($\int p_n^2\,d\mu > 0$).
3. **Floating-Point Failure Contrasts (Vandermonde Monomial Collapse vs Orthogonal Clenshaw):**
   - Construct explicit high-degree polynomial approximation / moment-fitting instances where the monomial Vandermonde system suffers catastrophic `binary64`/`binary32` ill-conditioning and loss of orthogonality, while exact rational orthogonal projection / Clenshaw evaluation remains exact.
4. **Bit-Exact C11/SIMD Exact Integer/Fixed-Point Clenshaw & Discrete Chebyshev Transform Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement a pure C11 SIMD-dispatched (`scalar`, `AVX2`, `AVX-512F`) exact integer/fixed-point Clenshaw three-term recurrence evaluator (for Chebyshev/Legendre/Hermite integer-scaled recurrences) with `int64` exact accumulation.
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across varied degrees and batch sizes, with full throughput/speedup benchmarks.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/PyTorch required) + independent C11 native verifier/kernel compiled with strict flags (`-std=c11 -O3 -Wall -Wextra -Werror`) and sanitizer check.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (indefinite Hankel matrix failing Favard, forged non-interlacing pseudo-roots, degree-$2n$ Gauss quadrature exactness violation, wrong Christoffel–Darboux normalization constant).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (Apache-2.0), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, recurrence/Christoffel-Darboux/Hankel/quadrature/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6V_ORTHOGONAL_POLYNOMIALS_CERTS_DEC11.md`
