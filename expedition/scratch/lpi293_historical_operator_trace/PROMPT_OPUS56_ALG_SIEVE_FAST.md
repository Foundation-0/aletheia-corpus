# Deterministic C11 Exact Algebraic-DNA Fingerprinter (`hist_alg_sieve.c`)

`ALGEBRAIC_OBJECTS_PURE_MATH.json` is ALREADY generated and validated on disk (`22` historical exact-integer objects + `14` modern pure-math exact-integer objects = `308` pairs; zero floats; zero repo browsing needed!).

Build the standalone, zero-dependency, 100% deterministic ISO C11 algebraic fingerprinting tool `hist_alg_sieve.c` directly against this file, compile it with `-O3` and `-O0 -fsanitize=address,undefined`, verify exact byte-for-byte SHA-256 parity, and write a concise receipt.

## Paths (Do NOT browse other repos — read ONLY `ALGEBRAIC_OBJECTS_PURE_MATH.json`!)
- Input JSON: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json`
- Output dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/`
- Deliverables:
  1. `hist_alg_sieve.c` + compiled binaries `hist_alg_sieve` (`-O3`) and `hist_alg_sieve_san` (`-O0 -g -fsanitize=address,undefined`)
  2. `ALG_SIEVE_RESULTS.json`
  3. `RECEIPT_OPUS56_ALG_SIEVE.md` (strictly `<= 22` lines)

## Exact C11 Engine Architecture (Pure Integer & Modular Arithmetic — ZERO Floats in Algebra!)
1. **Strict Self-Contained JSON Parser (ISO C11, libc only):**
   - Parse `historical_objects` and `modern_objects`: `id`, `scholar_or_domain`, `century_ce`, `kind` (`"poly"`, `"sym_matrix"`, `"sequence"`), `coeffs` (int64 array up to deg 12), `dim` (up to 8) + `entries` (int64 array), `terms` (int64 array up to 16).
2. **Exact Characteristic Polynomial Engine (for `"sym_matrix"`):**
   - Compute exact integer characteristic polynomial $P_M(x) = \det(x I - M) \in \mathbb{Z}[x]$ using exact `__int128` Faddeev-LeVerrier (`c_k = -tr(M B_k) / k`, exact division verified with remainder `0`!). Verify Cayley-Hamilton `P_M(M) == 0` in `--self-test`!
   - Also compute exact PSD/semidefinite flag (all roots $\ge 0$ via Sturm sign count on $(-\infty, 0)$) and for `dim == 3` compute exact trace-centered cusp discriminant sign (`4 r^6 - D^2 == 0` exact check in `__int128`!).
3. **Exact Modular Distinct-Degree Factorization (Frobenius Cycle-Type DNA) mod 12 Odd Primes:**
   - Primes: `P = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41}`.
   - For EVERY `"poly"` and EVERY `"sym_matrix"` (via its exact characteristic polynomial $P_M(x)$):
     - Reduce $f(x) \bmod p$ (if leading coeff $\equiv 0 \pmod p$, mark prime as `DEG_DROP`; else normalize monic mod $p$).
     - Compute $\gcd(f, f') \bmod p$: if $\deg \gcd > 0$, mark prime as `RAMIFIED` (and also run DDF on the square-free part `f / gcd(f, f')` so we capture the exact factor-degree multiset cleanly!).
     - Run exact Distinct-Degree Factorization: for $d = 1, 2, \dots, \deg(g)$, compute $h(x) = x^{p^d} - x \bmod (g, p)$ via deterministic modular binary exponentiation of polynomials, take $u = \gcd(g, h)$, record multiplicity `deg(u) / d` copies of degree `d`, divide $g \leftarrow g / u$.
     - Sort the factor-degree multiset at each prime $p$ and encode each prime's Frobenius cycle type into a canonical `uint64_t` hash + aggregate counts across the 12 primes (`split_cnt`, `irred_cnt`, `ramified_cnt`, `partial_cnt`, and exact **12-prime Frobenius signature**!).
4. **Exact Primitive-PRS Sturm Real-Root & Repeated-Root Cusp Signature (Exact `__int128` Integer Arithmetic):**
   - Compute primitive part $g = \gcd_{\mathbb{Z}}(f, f')$ via subresultant / primitive PRS in `__int128` (zero floats!), recording exact `repeated_root_deg = deg(gcd(f, f'))` (`>= 1` flags an exact algebraic double/triple-root cusp!).
   - Run exact integer primitive Sturm sequence on the square-free part $f_{\mathrm{sf}} = f / g$ to get exact `distinct_real_roots`, `all_real_flag` (`distinct_real_roots + repeated_root_deg == degree` when all repeated roots are real — check on $g$ recursively too!), and `neg_real_roots` (for PSD check on matrices!).
5. **Exact Forward Finite-Difference & Modular Berlekamp-Massey Engine (for `"sequence"`):**
   - Compute exact forward differences $\Delta^k a$ over `__int128` up to $k = 8$: record exact `z_vanish_order = min k where Delta^k a == 0` (or `-1` if non-vanishing up to len-1).
   - For primes `p in {3, 5, 7, 11}`, record exact `mod_p_vanish_order[p] = min k where Delta^k a == 0 (mod p)` (notice how `n^3` vanishes at `k=3 mod 3` vs `k=4 over Z`, while Shen Kuo's binomial `C(n+2,3)` stays `k=4` in BOTH $\mathbb{Z}$ and $\mathbb{F}_3$!).
   - Run exact modular Berlekamp-Massey over $\mathbb{F}_{101}$ and $\mathbb{F}_{103}$ to get exact minimal linear-recurrence degree `bm_deg` (separating low-order polynomial/linear recurrences from non-linear Catalan sequences like Minggatu!).
6. **Coordinate-Free Exact Algebraic DNA Matching + Permutation Null (`B = 10000`, `splitmix64`, seed `0xA1E7E1A293ULL`):**
   - Compute an exact integer **Algebraic DNA Similarity Score** between every `(hist_i, mod_j)` pair (combining exact matches on: kind-compatible algebraic invariants, exact degree, exact repeated-root cusp multiplicity, exact all-real-rootedness, exact 12-prime Frobenius cycle-type multiset overlap — weighted strongly when non-ramified primes match exact factor-degree partitions! — exact finite-difference Z & mod-p vanishing signatures, and exact Berlekamp-Massey recurrence degree!).
   - Specifically separate:
     - **(A) Exact Algebraic Isomorphism / Same-Galois-Class Matches:** pairs with identical Galois Frobenius spectrum or identical cusp/finite-difference DNA (e.g., `buzjani_heptagon_cubic` vs `c7_spectral_minimal_cubic`, `tusi`/`khayyam` cubic cusps vs `incentre_sq_gram_8x`/`heptagon_cone_gram_4x`/`gram_envelope_3d_cusp_poly`, `shen_kuo`/`karaji` vs `fp_monomial` sequences!).
     - **(B) Exact 1-Step Degree / Dimension Lift Pairs:** pairs sharing cusp or Galois sub-structure with `deg_mod == deg_hist + 1` or `dim_mod == dim_hist + 1` (e.g., 3D cubic cusps $\to$ 4D `rank4_axial_3plus1_gram` / `maxwell_caustic_fold_poly`!).
   - Run **exact permutation null (`B = 10000`, `splitmix64`)** permuting the modern-object algebraic DNA labels (wait: permuting modern-object rows gives identical score distribution per historical object; to test cross-object specificity cleanly, permute the **feature components independently across objects** OR permute the **12-prime Frobenius cycle-type columns / invariant slots across objects** while preserving marginal distributions of each invariant slot, AND verify the null invariant in `--self-test`!). Compute exact empirical $p = (\text{hits} + 1)/(B + 1)$ and **Holm-Bonferroni adjusted $p_{\mathrm{Holm}}$** across all `22 * 14 = 308` pairs!
   - Test explicitly whether **exact Algebraic DNA breaks Holm-Bonferroni significance (`p_holm <= 0.05`)** where coarse 24-bit text labels got `0`!

## Build, Verification, and Receipt
1. Compile BOTH with zero warnings:
   - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_alg_sieve hist_alg_sieve.c`
   - `gcc -std=c11 -O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined -o hist_alg_sieve_san hist_alg_sieve.c`
2. Run `--self-test` on BOTH binaries (must verify Cayley-Hamilton `P_M(M) == 0`, Sturm root counts on `x^3 - 3x + 2` [double root cusp], `x^3 + 2x - 2` [1 real root], `8x^3 + 4x^2 - 4x - 1` [3 real roots, `C_3` Frobenius only 1+1+1 or 3!], `x^4 + 1` [splits mod all primes!], and exact finite-difference vanishing of `n^3` vs `C(n+2,3)`).
3. Run 3x reproducibility check (2x `-O3`, 1x `-O0 + ASan/UBSan`) on `ALGEBRAIC_OBJECTS_PURE_MATH.json` -> verify **exact byte-for-byte identical SHA-256** of both stdout AND `ALG_SIEVE_RESULTS.json`! Remove temp copies.
4. Keep ALL deliverables free of em/en dashes, `/home/` paths, and internal tracking tags (`LPI-`, `SOP-`, `EXP-`).
5. Write `RECEIPT_OPUS56_ALG_SIEVE.md` (**strictly `<= 22` lines**) with:
   - Build flags, 0 warnings, 0 ASan/UBSan errors, `--self-test` PASS
   - Byte-identical SHA-256 (stdout + `ALG_SIEVE_RESULTS.json`) across 2x `-O3` & 1x `-O0+ASan/UBSan` + wall time in ms
   - Counts (`22` historical, `14` modern, `308` pairs), **Holm-significant algebraic DNA matches (`p_holm <= 0.05`)** vs `0` for coarse text tags!
   - Top 6 Exact Algebraic DNA Matches + Top 4 Exact Lift-Gap Pairs (1 crisp line each with Frobenius/Sturm/FD signature & `p_holm`!)
   - SHA-256 of `hist_alg_sieve.c`, `ALGEBRAIC_OBJECTS_PURE_MATH.json`, and `ALG_SIEVE_RESULTS.json`.
