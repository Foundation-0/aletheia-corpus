# Build & Self-Publish `Foundation-0/orthogonal-gram-schmidt-qr-certs` (Exact Rational Householder/Givens QR, CGS vs MGS, Läuchli Normal-Equations Collapse Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/orthogonal-gram-schmidt-qr-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/orthogonal-gram-schmidt-qr-certs`.

## Mathematical & Numerical Linear Algebra Core (Zero-Shared-Code Exact Rational Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and formal floating-point obstructions for **orthogonalization, QR factorization, and linear least squares**:
1. **Exact Cleared-Denominator Rational Gram–Schmidt ($A = Q R$, $Q^\top Q = D$):**
   - Certify exact rational Classical Gram–Schmidt (CGS) and Modified Gram–Schmidt (MGS) without square roots: $A = Q R$ with unit-upper-triangular $R$, strictly diagonal $D = Q^\top Q \succ 0$, exact **CGS = MGS algebraic equivalence** in $\mathbb{Q}$ (`0` rational residual!), exact **Gram determinant identity** $\det(A^\top A) = \prod_j D_{jj}$, and exact **Hadamard volume bound** $\det(A^\top A) \le \prod_j \|a_j\|_2^2$ with equality iff columns are mutually orthogonal!
2. **Exact Rational Householder Reflections ($O(n, \mathbb{Q})$) & Pythagorean Givens Rotations ($SO(n, \mathbb{Q})$):**
   - For rational nonzero vectors $v \in \mathbb{Q}^n$, construct exact Householder reflectors $H(v) = I - \frac{2}{v^\top v} v v^\top \in O(n, \mathbb{Q})$ and certify exact involution $H^2 = I$, orthogonality $H^\top H = I$, reflection determinant $\det H = -1$, and exact Euclidean norm preservation $\|H x\|_2^2 = \|x\|_2^2$!
   - Construct exact rational-norm Householder QR factorizations ($A = Q R$ with $Q^\top Q = I$ exact in $\mathbb{Q}$ via Pythagorean column norms!) and exact Pythagorean Givens plane rotations $G \in SO(n, \mathbb{Q})$ ($\det G = +1$, zeroing subdiagonal entries with `0` rational residual!).
   - Certify exact **least-squares optimality & Pythagorean residual decomposition** $\|A x - b\|_2^2 = \|A x^* - b\|_2^2 + \|A(x - x^*)\|_2^2$ and exact normal-equation orthogonality $A^\top(b - A x^*) = 0$!
3. **Exact Läuchli Matrix Normal-Equations Rank-Collapse & CGS-vs-MGS-vs-Householder Orthogonality Obstructions:**
   - For the classic **Läuchli matrix** $A_\varepsilon = \begin{pmatrix} 1 & 1 & 1 \\ \varepsilon & 0 & 0 \\ 0 & \varepsilon & 0 \\ 0 & 0 & \varepsilon \end{pmatrix}$:
     - Certify exact $\mathbb{Q}$ nonsingularity $\det(A_\varepsilon^\top A_\varepsilon) = \varepsilon^4 (3 + \varepsilon^2) > 0$ (`rank = 3` for every $\varepsilon \neq 0$!),
     - Construct explicit **IEEE-754 binary32 ($\varepsilon = 2^{-13}$) and binary64 ($\varepsilon = 2^{-27}$) obstructions** proving constructively:
       1. Normal equations $A_\varepsilon^\top A_\varepsilon$ evaluate to the rank-1 all-ones matrix ($1 + \varepsilon^2 \equiv 1$, determinant `0`, Cholesky fails!),
       2. **Classical Gram–Schmidt (CGS)** loses orthogonality catastrophically (`|q_2^T q_3| ≈ 1/2`!),
       3. **Modified Gram–Schmidt (MGS)** retains much better orthogonality on Läuchli, while an explicit ill-conditioned 3-column witness separates MGS ($O(\kappa u)$ orthogonality loss) from **Householder QR / Twice-is-Enough CGS2** ($O(u)$ orthogonality preserved!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched Householder reflector application (`d * x - 2 * (v·x) * v`, where `d = v·v`) & exact norm-squared preservation ($\|H x\|_2^2 = d^2 \|x\|_2^2$) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Gram-matrix $Q^\top Q$ & orthogonal-projection inner-product kernels (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/orthogonal-gram-schmidt-qr-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/orthogonal-gram-schmidt-qr-certs` (`gh repo create Foundation-0/orthogonal-gram-schmidt-qr-certs --public --description "Exact rational, Householder/Givens QR, CGS vs MGS Lauchli collapse obstruction, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8P_ORTHOGONAL_GRAM_SCHMIDT_QR_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
