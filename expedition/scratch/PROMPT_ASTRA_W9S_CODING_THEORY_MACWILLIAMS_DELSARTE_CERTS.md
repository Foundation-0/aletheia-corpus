# Build & Self-Publish `Foundation-0/coding-theory-macwilliams-delsarte-certs` (Exact Finite-Field Linear Code Weight Enumerators, MacWilliams Duality, Krawtchouk Orthogonality, Golay Self-Dual Certs, Delsarte LP Farkas Non-Existence Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`Foundation-0/coding-theory-macwilliams-delsarte-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/coding-theory-macwilliams-delsarte-certs`.

## Mathematical & Coding-Theory Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact arbitrary-precision integer (`int` / `fractions.Fraction`) algebraic certificates and linear-code impossibility obstructions for **algebraic coding theory, MacWilliams duality, Krawtchouk polynomials, and Delsarte linear-programming bounds**:
1. **Exact Linear-Code Weight Enumerator & MacWilliams Transform Identity Certificates:**
   - Over $\mathbb{F}_2$, $\mathbb{F}_3$, and $\mathbb{F}_5$, construct explicit generator matrices $G$ and exact parity-check matrices $H$ ($G H^\top = 0$) for classical linear codes (Hamming $[7,4,3]_2$, Extended Hamming $[8,4,4]_2$, Simplex $[7,3,4]_2$, Reed–Muller $\mathrm{RM}(1,4)$ $[16,5,8]_2$, Ternary Hamming $[4,2,3]_3$, Extended Ternary Golay $[12,6,6]_3$, Extended Binary Golay $[24,12,8]_2$, and MDS Reed–Solomon codes over $\mathbb{F}_5$):
     - Independently enumerate the exact weight distribution $A_w(C)$ of $C$ AND $A_w(C^\perp)$ of the dual code $C^\perp$ by direct exhaustive codeword traversal (`2^12 = 4096` for $[24,12,8]_2$, `3^6 = 729` for $[12,6,6]_3$!), and verify the **exact MacWilliams Transform Identity**
       $$A_j(C^\perp) = \frac{1}{|C|} \sum_{i=0}^{n} A_i(C)\, K_j^{(n,q)}(i)$$
       for EVERY $j = 0 \dots n$ with **`0` rational residual**!
     - Certify **exact self-duality** ($C = C^\perp$, $A_j(C) = A_j(C^\perp)$) for $[8,4,4]_2$, $[12,6,6]_3$ (weights $\in \{0, 6, 9, 12\}$ divisible by $3$!), and $[24,12,8]_2$ (doubly-even weights $\in \{0, 8, 12, 16, 24\}$: $A_0=1, A_8=759, A_{12}=2576, A_{16}=759, A_{24}=1$, sum $= 4096$!), verifying Gleason divisibility!
2. **Exact Krawtchouk Polynomial Recurrence, Orthogonality & Involution Certificates:**
   - Certify exact integer Krawtchouk polynomials $K_j^{(n,q)}(i) = \sum_{r=0}^j (-1)^r (q-1)^{j-r} \binom{i}{r} \binom{n-i}{j-r}$ against TWO independent zero-shared-code oracles (closed binomial sum vs three-term recurrence):
     - Certify **exact Krawtchouk weighted orthogonality**: $\sum_{i=0}^n \binom{n}{i}(q-1)^i K_r(i) K_s(i) = q^n \binom{n}{r}(q-1)^r \delta_{r,s}$ (`0` integer residual!).
     - Certify **exact Krawtchouk involution matrix identity**: $K^2 = q^n I_{n+1}$ (`0` integer residual!), and exact symmetry $(q-1)^j \binom{n}{j} K_i(j) = (q-1)^i \binom{n}{i} K_j(i)$!
3. **Exact Delsarte LP Dual-Polynomial Non-Existence Obstructions vs Classical Bounds & Binary64 Krawtchouk Drift:**
   - Certify exact rational **Delsarte linear-programming dual certificates** $f(x) = \sum_{j=0}^n f_j K_j^{(n,q)}(x)$ satisfying $f_0 = 1$, $f_j \ge 0$ for all $j \ge 1$, and $f(i) \le 0$ for all $i \ge d$, proving the exact non-existence ceiling $|C| \le f(0) / f_0$ for ANY code (linear OR nonlinear!) of length $n$ and minimum distance $d$:
     - Construct explicit exact-$\mathbb{Q}$ Delsarte dual witnesses proving **strict impossibility** of impossible parameters (including Plotkin, Elias–Bassalygo, MRRW-style, and exact linear-code exclusions like ruling out binary $(n=10, d=5, M > 12)$, $(n=16, d=6, M > 256)$, ternary $(n=11, d=6, M > 132)$, and proving **exact tightness** of the extended Golay $[24,12,8]_2$ and Hamming $[7,4,3]_2$ codes where Delsarte LP equals exact code size $4096$ and $16$!).
     - Construct explicit **Singleton-bound tightness (MDS) vs non-MDS obstruction** witnesses (proving binary codes with $n \ge 4$ and $2 \le k \le n-2$ CANNOT meet the Singleton bound $d = n - k + 1$, whereas $\mathbb{F}_5$ RS codes meet it with `0` gap!).
     - Exhibit explicit **binary64 alternating-binomial Krawtchouk cancellation witnesses** ($n = 48 \dots 64$) where floating-point Krawtchouk evaluation violates dual sign condition $f(i) \le 0$ or breaks $K^2 = q^n I$ while exact arbitrary-precision integers stay exact!

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` integer batched MacWilliams / Krawtchouk matrix-vector product ($K A$) and Delsarte dual inequality sign-verification ($f(i) \le 0$ for $i \ge d$, $f_j \ge 0$) (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `uint32_t` / `uint64_t` batched binary linear-code codeword generation & Hamming-weight histogram accumulation (including full `[24,12,8]_2` Golay enumeration!) (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/coding-theory-macwilliams-delsarte-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `Foundation-0/coding-theory-macwilliams-delsarte-certs` (`gh repo create Foundation-0/coding-theory-macwilliams-delsarte-certs --public --description "Exact integer MacWilliams duality, Krawtchouk orthogonality, Golay self-dual certificates, Delsarte LP non-existence obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W9S_CODING_THEORY_MACWILLIAMS_DELSARTE_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
