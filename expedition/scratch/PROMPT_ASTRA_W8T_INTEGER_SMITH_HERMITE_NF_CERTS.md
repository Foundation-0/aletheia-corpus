# Build & Self-Publish `Foundation-0/integer-smith-hermite-nf-certs` (Exact Unimodular Smith & Hermite Normal Forms, Determinantal Divisors, Integer Farkas Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/integer-smith-hermite-nf-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/integer-smith-hermite-nf-certs`.

## Mathematical & Algebraic Number/Lattice Core (Zero-Shared-Code Exact Integer Unimodular Certificates + Obstructions)
Establish exact `int` / `fractions.Fraction` algebraic certificates and obstructions for **Hermite Normal Form (HNF), Smith Normal Form (SNF), and linear Diophantine systems over $\mathbb{Z}$**:
1. **Exact Unimodular Smith Normal Form ($U A V = S$) & Determinantal-Divisor Certificates:**
   - For integer matrices $A \in \mathbb{Z}^{m \times n}$ (square, rectangular, rank-deficient, full-rank, and simplicial boundary matrices $\partial_2(\mathbb{R}P^2)$ / lattice basis matrices!), produce explicit integer unimodular witnesses $(U, U^{-1}, V, V^{-1}, S)$ certifying:
     - Exact unimodularity $U U^{-1} = I_m, V V^{-1} = I_n$ and $|\det U| = |\det V| = 1$ (zero rational denominators!),
     - Exact decomposition $U A V = S = \operatorname{diag}(d_1, \dots, d_r, 0, \dots, 0)$ with strict divisibility chain $d_1 \mid d_2 \mid \dots \mid d_r$ ($d_i > 0$),
     - Exact **determinantal-divisor identity**: for every $1 \le k \le r$, certify independently that $\prod_{i=1}^k d_i = \gcd(\text{all } k\times k \text{ minors of } A)$ (`0` discrepancy!), proving uniqueness of the invariant factors $(d_1, \dots, d_r)$ and exact finite abelian quotient structure $\mathbb{Z}^m / A\mathbb{Z}^n \cong \bigoplus_{i=1}^r \mathbb{Z}/d_i\mathbb{Z} \oplus \mathbb{Z}^{m-r}$!
2. **Exact Column/Row Hermite Normal Form ($A W = H$) & Lattice-Equivalence Certificates:**
   - Certify exact unimodular $W \in \mathrm{GL}_n(\mathbb{Z})$ ($W W^{-1} = I_n$) putting full-rank $A$ into unique canonical lower-triangular HNF $H$ ($h_{ii} > 0$, $0 \le h_{ij} < h_{ii}$ for $j < i$), certifying exact **lattice covolume preservation** $\prod_i h_{ii} = |\det A|$ and exact two-way lattice membership ($A\mathbb{Z}^n = H\mathbb{Z}^n$)!
3. **Exact Linear Diophantine Solvability & Integer Farkas Obstruction Certificates ($A x = b, x \in \mathbb{Z}^n$):**
   - Certify the exact **Smith-form solvability theorem**: $A x = b$ has $x \in \mathbb{Z}^n$ iff $d_i \mid (U b)_i$ for all $1 \le i \le r$ and $(U b)_i = 0$ for all $i > r$!
   - For EVERY **feasible** system, provide an explicit integer solution $x \in \mathbb{Z}^n$ certified by $A x = b$!
   - For EVERY **rationally-solvable yet integer-infeasible** system (e.g. $2x_1 + 4x_2 = 1$, or multi-dimensional torsion obstructions!), provide BOTH a rational solution $x_{\mathbb{Q}} \in \mathbb{Q}^n$ ($A x_{\mathbb{Q}} = b$) AND an explicit **Integer Farkas obstruction vector** $y \in \mathbb{Q}^m$ certifying:
     $$y^\top A \in \mathbb{Z}^n \quad \text{AND} \quad y^\top b \notin \mathbb{Z}$$
     proving unconditionally in 1 dot product that NO $x \in \mathbb{Z}^n$ can exist!
   - Construct explicit **binary64 determinant / SVD rank & torsion failure witnesses** where floating-point determinant rounding (`det = 1` vs `det = 0` or `2` on ill-conditioned unimodular-perturbed integer matrices!) falsely classifies a unimodular matrix as singular or misses a non-unit invariant factor `d_r = 2`!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched unimodular identity checks ($U U^{-1} = I$), SNF decomposition verification ($U A V = S$), and HNF lattice-membership residual checks ($A x - b = 0$) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched integer-Farkas dot-product obstruction verification (checking `denom | (num^T A)_j` for all $j$ and `denom ∤ (num^T b)`) (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/integer-smith-hermite-nf-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/integer-smith-hermite-nf-certs` (`gh repo create Foundation-0/integer-smith-hermite-nf-certs --public --description "Exact unimodular Smith and Hermite normal form, determinantal divisor, integer Farkas obstruction, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W8T_INTEGER_SMITH_HERMITE_NF_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
