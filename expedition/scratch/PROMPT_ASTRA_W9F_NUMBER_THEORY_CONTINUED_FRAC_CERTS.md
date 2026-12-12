# Build & Self-Publish `Foundation-0/number-theory-continued-frac-certs` (Exact Continued-Fraction Convergents, Periodic $\sqrt{D}$ & Pell $D=61$ Fundamental Solutions, Stern–Brocot/Farey Mediants, Binary64 CF Truncation Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/number-theory-continued-frac-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/number-theory-continued-frac-certs`.

## Mathematical & Number-Theoretic Core (Zero-Shared-Code Exact Arbitrary-Precision Integer Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic certificates and floating-point obstructions for **continued fractions, Diophantine approximation, Farey/Stern–Brocot trees, and Pell's equation**:
1. **Exact Convergent Unimodularity, Best Approximation & Continuant Matrix Certificates:**
   - For finite continued fractions $[a_0; a_1, \dots, a_k]$ and exact rational numbers $r = P/Q$, certify exact matrix representation $\prod_{i=0}^k \begin{pmatrix} a_i & 1 \\ 1 & 0 \end{pmatrix} = \begin{pmatrix} p_k & p_{k-1} \\ q_k & q_{k-1} \end{pmatrix}$:
     - Exact **alternating unimodular determinant** $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n-1}$ (`0` residual!),
     - Exact **alternating bracket & Dirichlet inequality** (cleared of irrational floats!): for quadratic irrationals $\sqrt{D}$ (non-square $D$), certify exact sign alternation $(-1)^{n-1}(p_n^2 - D q_n^2) > 0$ and exact **Legendre / Hurwitz best-approximation gap** $|p_n^2 - D q_n^2| < 2\sqrt{D}$ squared to exact integer inequalities!
     - Certify exact **best rational approximation of the second kind** (exhaustive verification that no fraction $a/b$ with $1 \le b < q_{n+1}$ beats $|q_n \sqrt{D} - p_n|$ via cleared-denominator integer norms!).
2. **Exact Periodic Continued Fractions of $\sqrt{D}$ & Fundamental Pell Solutions (Including Bhāskara's $D = 61$ & $D = 109$!):**
   - Implement exact integer quadratic-irrational continued-fraction expansion $(m_k, d_k, a_k)$ (ZERO floating-point $\sqrt{D}$, using `math.isqrt(D)` ONLY!) for ALL non-square $D \in \{2, \dots, 120\}$:
     - Certify exact **palindromic period theorem** ($a_1, \dots, a_{L-1}$ is a palindrome and $a_L = 2 a_0$!),
     - Certify exact **minimal fundamental Pell solution** $(x_1, y_1)$ satisfying $x_1^2 - D y_1^2 = 1$ (and negative Pell $x_-^2 - D y_-^2 = -1$ iff period length $L$ is odd!), including exact verification of:
       - **$D = 61$** (odd period $L = 11$, negative Pell $(29718, 3805)$ and minimal positive Pell **$(1766319049, 226153980)$**!),
       - **$D = 109$** (odd period $L = 15$, minimal positive Pell **$(158070671986249, 15140424455100)$**!),
     - Certify exact **Brahmagupta–Pell multiplicative group powers** $(x_k + y_k\sqrt{D}) = (x_1 + y_1\sqrt{D})^k$ preserving $x_k^2 - D y_k^2 = 1$ identically!
3. **Exact Farey Sequence, Stern–Brocot Unimodularity & Binary64 Continued-Fraction Divergence Obstructions:**
   - Certify exact **Farey sequence $F_N$** neighbor unimodularity $b c - a d = 1$, exact **mediant insertion** $(a+c)/(b+d)$ strictly between $a/b$ and $c/d$, and exact **Euler totient cardinality identity** $|F_N| = 1 + \sum_{k=1}^N \varphi(k)$!
   - Construct explicit **IEEE-754 binary32 and binary64 continued-fraction divergence witnesses**: computing the continued fraction of `float(sqrt(61))` or `float(sqrt(109))` in binary32/binary64 corrupts the partial quotients mid-period (exact first divergent index certified!), completely missing the true palindromic period and failing to solve Pell's equation, whereas exact integer $(m_k, d_k, a_k)$ recursion recovers every period and fundamental solution cleanly!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched $2\times 2$ continuant matrix step (`[p_new, q_new] = a * [p, q] + [p_prev, q_prev]`) & unimodular determinant invariant check $p_n q_{n-1} - p_{n-1} q_n = (-1)^{n-1}$ (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Farey neighbor unimodularity ($b c - a d = 1$) & mediant-order verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/number-theory-continued-frac-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/number-theory-continued-frac-certs` (`gh repo create Foundation-0/number-theory-continued-frac-certs --public --description "Exact integer, continued-fraction convergent, Pell D=61/109 fundamental solution, Farey/Stern-Brocot, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9F_NUMBER_THEORY_CONTINUED_FRAC_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
