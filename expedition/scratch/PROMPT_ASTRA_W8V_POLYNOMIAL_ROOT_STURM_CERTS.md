# Build & Self-Publish `Foundation-0/polynomial-root-sturm-certs` (Exact Sturm Root Isolation, Descartes Rule, Routh–Hurwitz/Schur–Cohn Stability, Wilkinson $W_{20}$ Obstruction & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/polynomial-root-sturm-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/polynomial-root-sturm-certs`.

## Mathematical Core (Zero-Shared-Code Exact Rational/Integer Polynomial Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic certificates and numerical obstructions for **real root isolation, polynomial stability, and algebraic conditioning**:
1. **Exact Sturm Sequence Real-Root Counting & Square-Free Isolation Certificates:**
   - For arbitrary rational square-free polynomials $p(x) \in \mathbb{Q}[x]$ (explicitly verifying $\gcd(p, p') = 1$ via exact Euclidean polynomial remainder sequence!):
     - Construct the exact canonical **Sturm chain** $p_0 = p, p_1 = p', p_{k+1} = -\operatorname{rem}(p_{k-1}, p_k)$ in exact $\mathbb{Q}[x]$,
     - Certify the exact **Sturm theorem** $N(a, b] = V(a) - V(b)$ across nested dyadic bisection intervals isolating EVERY real root of degree $2..20$ polynomials (including Chebyshev, Legendre, Mignotte, and **Wilkinson's $W_{20}(x) = \prod_{k=1}^{20}(x - k)$**!) into disjoint rational brackets $(a_i, b_i)$ with exact sign changes $p(a_i) p(b_i) < 0$ and `V(a_i) - V(b_i) = 1`!
     - Certify **exact multiplicity-obstruction handling**: prove constructively that Sturm's theorem requires square-free division $p / \gcd(p, p')$ and show exact Sturm sign behavior at repeated roots $(x - r)^m$!
2. **Exact Descartes' Rule of Signs & Cauchy/Fujiwara Root-Bound Certificates:**
   - Certify exact **Descartes' Rule of Signs** ($N_+ \le V(\text{coeffs})$ and $V - N_+ \in 2\mathbb{Z}_{\ge 0}$, plus negative roots via $p(-x)$!), exact **Cauchy bound** $|r| \le 1 + \max_{k<n} |a_k / a_n|$ (cleared of roots via integer comparison!), and exact **Routh–Hurwitz Hurwitz-minor strict positivity** ($\Delta_1, \dots, \Delta_n > 0 \iff$ all roots in open left half-plane!) + **Schur–Cohn / Jury unit-disk stability** certificates!
3. **Exact Wilkinson's $W_{20}(x)$ Conditioning Obstruction & Mignotte Root-Separation Witness:**
   - For **Wilkinson's polynomial** $W_{20}(x) = \prod_{k=1}^{20}(x - k)$:
     - Certify via exact integer Sturm chain that $W_{20}$ has **20 distinct real roots** in $(0, 21)$,
     - Certify via exact rational Sturm chain on $W_{20}(x) - 2^{-23} x^{19}$ that the tiny perturbation (`-2^-23` on the $x^{19}$ term, relative magnitude `< 10^-8`!) **destroys 10 real roots** (Sturm count drops from **20 real roots down to ONLY 10 real roots**, proving 5 pairs fled into the complex plane — purely algebraically in exact $\mathbb{Q}$ with ZERO floating-point root finders!!),
     - Certify a **Mignotte polynomial** $x^n - (a x - 1)^2$ ($n = 6, 8, 10$) exhibiting two distinct real roots separated by $< a^{-(n/2+1)}$ that collapse into a spurious double/complex pair in IEEE-754 binary32 while exact Sturm isolation separates them cleanly!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer-scaled batched Horner polynomial evaluation at dyadic grid points & sign-variation counting $V(x)$ across Sturm chains (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Descartes sign-change counting & Cauchy-bound interval verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/polynomial-root-sturm-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/polynomial-root-sturm-certs` (`gh repo create Foundation-0/polynomial-root-sturm-certs --public --description "Exact rational, Sturm root-isolation, Routh-Hurwitz/Schur-Cohn, Wilkinson W20 obstruction, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8V_POLYNOMIAL_ROOT_STURM_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
