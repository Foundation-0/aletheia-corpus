# Build & Self-Publish `Foundation-0/combinatorics-catalan-dyck-motzkin-certs` (Exact Catalan–Dyck Bijections, André Reflection Principle, Narayana Refinement, Hankel Determinant = 1, Crossing Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/combinatorics-catalan-dyck-motzkin-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/combinatorics-catalan-dyck-motzkin-certs`.

## Mathematical & Enumerative-Combinatorics Core (Zero-Shared-Code Exact Integer/Rational Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic certificates and combinatorial obstructions for **Catalan Numbers, Dyck Paths, Narayana Polynomials, Motzkin Paths, Non-Crossing Partitions, and Hankel Determinants**:
1. **Exact Catalan Multi-Characterization, Segner Recurrence & André Reflection Bijection Certificates:**
   - Through $n \le 25$ (exact closed form & recurrence) and exhaustive enumeration through $n \le 9$ (`C_9 = 4,862` paths/trees/triangulations/partitions):
     - Certify **exact five-way combinatorial equality** (independent generators, `0` shared code!) matching $C_n = \frac{1}{n+1}\binom{2n}{n} = \binom{2n}{n} - \binom{2n}{n-1}$:
       1. Dyck paths of semilength $n$ (never dipping below $y = 0$),
       2. Full binary trees with $n$ internal nodes / $(n+1)$ leaves,
       3. Polygon triangulations of a convex $(n+2)$-gon,
       4. Non-crossing set partitions of $\{1, \dots, n\}$ (`NC(n)`),
       5. Exact **Segner convolution recurrence** $C_{n+1} = \sum_{k=0}^n C_k C_{n-k}$ (`0` residual!).
     - Certify **exact André Reflection Principle bijection**: exhaustively enumerate ALL $\binom{2n}{n}$ balanced lattice paths from $(0,0)$ to $(2n,0)$ for $n \le 8$; partition into good (Dyck) vs bad (hitting $y = -1$); apply the exact first-hit suffix reflection map $\Phi$ to every bad path and certify **exact bijection** (`0` collisions, `100%` surjective) onto ALL $\binom{2n}{n-1}$ paths from $(0,0)$ to $(2n, -2)$, proving constructively $|\text{Dyck}_n| = \binom{2n}{n} - \binom{2n}{n-1} = \frac{1}{n+1}\binom{2n}{n}$!
     - Certify **exact Chung–Feller Theorem**: across all $\binom{2n}{n}$ balanced lattice paths of length $2n$, the number of paths spending exact even number $2k$ steps below the $x$-axis is **strictly uniform** $= \frac{1}{n+1}\binom{2n}{n} = C_n$ for every $k \in \{0, 1, \dots, n\}$ (`0` discrepancy!).
2. **Exact Narayana Refinement, Motzkin Binomial Transform & Unit Hankel Determinant Certificates:**
   - Certify **exact Narayana peak refinement**: $N(n, k) = \frac{1}{n}\binom{n}{k}\binom{n}{k-1}$ equals the exact count of Dyck paths of semilength $n$ with exactly $k$ peaks (`UD`), satisfies exact palindrome symmetry $N(n, k) = N(n, n + 1 - k)$, and sums to $\sum_{k=1}^n N(n, k) = C_n$ (`0` residual!).
   - Certify **exact Motzkin–Catalan binomial transform & Riordan inversion**:
     $$M_n = \sum_{k=0}^{\lfloor n/2 \rfloor} \binom{n}{2k} C_k, \qquad C_{n+1} = \sum_{k=0}^{n} \binom{n}{k} M_k$$
     verified against independent exhaustive Motzkin-path enumeration (`0` residual!).
   - Certify **exact Catalan Hankel Determinant Theorem** via exact fraction-free Bareiss integer determinant AND independent exact rational $L D L^\top$ factorization for ALL sizes $1 \le m \le 14$:
     $$\det\big[C_{i+j}\big]_{0 \le i,j \le m-1} = 1, \qquad \det\big[C_{i+j+1}\big]_{0 \le i,j \le m-1} = 1$$
     (and exact **Motzkin Hankel determinant** $\det[M_{i+j}]_{0 \le i,j \le m-1} = 1$!) proving that the Catalan sequence is uniquely characterized by simultaneous unit Hankel and shifted-Hankel determinants!
3. **Exact Non-Crossing vs Bell-Number Crossing Obstruction, Ballot-Tie Violation & Binary64 Hankel Catastrophic Cancellation:**
   - **Crossing Partition Obstruction ($n \ge 4$):** Certify that $|NC(n)| = C_n$ equals the Bell number $B_n$ for $n \in \{1, 2, 3\}$ (`1, 2, 5`), then **strictly separates at $n = 4$** (`C_4 = 14 < 15 = B_4`) due to the unique crossing partition $\{\{1, 3\}, \{2, 4\}\}$ (`1 < 2 < 3 < 4` interleaved blocks!), certifying exact crossing deficit $B_n - C_n$ through $n = 9$ (`B_9 - C_9 = 21,147 - 4,862 = 16,285`)!
   - **Strict Ballot-Problem Boundary Obstruction:** For candidate votes $p \ge q$, certify Bertrand's ballot count $\frac{p - q}{p + q}\binom{p+q}{p}$ strictly-ahead paths and certify the exact **equal-vote strict-lead impossibility** ($p = q \implies 0$ paths remain strictly positive at the final step!).
   - **Shifted-2 Hankel Non-Unit Growth:** Certify that shifting the Catalan Hankel matrix by $2$ ($\det[C_{i+j+2}]_{0\le i,j \le m-1} = m + 1$) breaks unit determinant with exact linear progression $m + 1$!
   - Exhibit explicit **binary64 Catalan Hankel determinant explosion/collapse witnesses** (where float64 LU determinant of $[C_{i+j}]_{m \times m}$ loses all precision and returns huge spurious numbers or negative values by $m = 10..14$ while exact Bareiss integer determinant returns exact `1`!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched Dyck-path running-prefix nonnegativity, final-zero balance, peak-count (Narayana) & Chung–Feller below-axis counting across packed path bitmasks (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched Segner convolution $C_{n+1} = \sum_{k=0}^n C_k C_{n-k}$ & Motzkin–Catalan binomial-transform checks (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/combinatorics-catalan-dyck-motzkin-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/combinatorics-catalan-dyck-motzkin-certs` (`gh repo create Foundation-0/combinatorics-catalan-dyck-motzkin-certs --public --description "Exact integer Catalan-Dyck bijections, Andre reflection, Chung-Feller uniformity, Narayana refinement, unit Hankel determinants, crossing obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10O_COMBINATORICS_CATALAN_DYCK_MOTZKIN_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
