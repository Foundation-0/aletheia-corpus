# Build & Self-Publish `Foundation-0/combinatorial-young-tableaux-schur-certs` (Exact Hook-Length Formula, Robinson–Schensted–Knuth Bijection, Greene's LIS/LDS Theorem, Kostka Dominance Obstruction, Jacobi–Trudi Schur Equality & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/combinatorial-young-tableaux-schur-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/combinatorial-young-tableaux-schur-certs`.

## Mathematical & Algebraic-Combinatorics Core (Zero-Shared-Code Exact Integer Certificates + Obstructions)
Establish exact arbitrary-precision integer (`int`) algebraic certificates and combinatorial obstructions for **Young tableaux, the Robinson–Schensted–Knuth (RSK) correspondence, and Schur symmetric polynomials**:
1. **Exact Hook-Length Formula, Exhaustive SYT Enumeration & Frobenius–Burnside Sum-of-Squares:**
   - For ALL integer partitions $\lambda \vdash n$ across $n \in \{1, 2, 3, 4, 5, 6, 7\}$ (plus selected high-dimensional partitions for $n \in \{8, 10, 12\}$):
     - Certify **Frame–Robinson–Thrall Hook-Length Formula** $f^\lambda = \frac{n!}{\prod_{(i,j)\in\lambda} h_\lambda(i,j)}$ against TWO zero-shared-code independent oracles: (a) direct recursive enumeration of all Standard Young Tableaux (SYT) of shape $\lambda$, and (b) exact **Young's lattice branching recurrence** $f^\lambda = \sum_{\mu \lessdot \lambda} f^\mu$ (`0` discrepancy across every partition!).
     - Certify exact **conjugate-shape duality** $f^{\lambda'} = f^\lambda$ and exact **Frobenius–Young sum-of-squares identity** $\sum_{\lambda \vdash n} (f^\lambda)^2 = n!$ (`0` residual for all $n \le 7$!).
     - Certify exact **Frobenius–Schur involution count**: $\sum_{\lambda \vdash n} f^\lambda = \#\{\pi \in S_n : \pi^2 = \mathrm{id}\}$ (exact bijection with symmetric RSK pairs $(P, P)$!).
2. **Exact Robinson–Schensted–Knuth (RSK) Bijection & Greene's Theorem Certificates:**
   - Exhaustively run **Schensted row-insertion** $\pi \mapsto (P(\pi), Q(\pi))$ and independent **inverse reverse-bumping** $(P, Q) \mapsto \pi$ over ALL $n!$ permutations of $S_n$ for $n = 1 \dots 7$ ($1 + 2 + 6 + 24 + 120 + 720 + 5040 = 5,913$ permutations!), certifying:
     - Exact bijection round-trip $\text{RSK}^{-1}(\text{RSK}(\pi)) = \pi$ with `0` collisions across all $5,913$ permutations!
     - Exact **symmetry under permutation inversion**: $(P(\pi^{-1}), Q(\pi^{-1})) = (Q(\pi), P(\pi))$ for EVERY permutation!
     - Exact **Greene's Theorem**: for EVERY permutation $\pi$, prove $\lambda_1(\pi)$ equals the exact length of the longest increasing subsequence (LIS), $\lambda'_1(\pi)$ equals the exact length of the longest decreasing subsequence (LDS), and more generally $\sum_{i=1}^k \lambda_i(\pi)$ equals the exact maximum sum of lengths of $k$ disjoint increasing subsequences (`0` exceptions across all $5,913$ permutations!).
3. **Exact Kostka-Number Dominance-Order Obstruction & Jacobi–Trudi Determinant Identity:**
   - Certify **exact Kostka numbers $K_{\lambda\mu}$** (count of Semistandard Young Tableaux of shape $\lambda$ and content $\mu$) across all pairs $(\lambda, \mu) \vdash n$ ($n \le 6$), verifying exact **dominance-order obstruction**:
     - Prove constructively that $K_{\lambda\mu} > 0 \iff \lambda \unrhd \mu$ ($\sum_{i=1}^k \lambda_i \ge \sum_{i=1}^k \mu_i$ for all $k$), exhibiting explicit incomparable-partition obstructions (starting at $n = 6$: $\lambda = (3, 3)$ vs $\mu = (4, 1, 1)$ where NEITHER $\lambda \unrhd \mu$ NOR $\mu \unrhd \lambda$, proving $K_{(3,3),(4,1,1)} = K_{(4,1,1),(3,3)} = 0$!).
   - Certify the exact **Jacobi–Trudi Determinant Identity** at integer evaluations $x = (x_1, \dots, x_m) \in \mathbb{Z}^m$:
     $$s_\lambda(x_1, \dots, x_m) = \det\!\left(h_{\lambda_i - i + j}(x)\right)_{1 \le i, j \le \ell(\lambda)} = \sum_{T \in \mathrm{SSYT}(\lambda, m)} x^T$$
     verified via exact Bareiss integer determinant against direct SSYT monomial summation (`0` residual!), plus explicit **binary64 factorial/hook-product overflow witnesses** ($n \ge 23$, $23! > 2^{53}$) where floating-point Hook-Length evaluation produces wrong non-integer dimensions while exact arbitrary-precision integers give exact $f^\lambda$!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched partition dominance-order ($\lambda \unrhd \mu$) prefix-sum checker & conjugate-diagram hook-length product verifier (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int32_t` / `int64_t` batched SYT/SSYT strict-column & weak-row monotonicity certificate checker across packed tableau arrays (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/combinatorial-young-tableaux-schur-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/combinatorial-young-tableaux-schur-certs` (`gh repo create Foundation-0/combinatorial-young-tableaux-schur-certs --public --description "Exact integer Hook-Length, RSK bijection, Greene LIS/LDS theorem, Kostka dominance obstructions, Jacobi-Trudi Schur identity, and AVX-512F certificates"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9O_COMBINATORIAL_YOUNG_TABLEAUX_SCHUR_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
