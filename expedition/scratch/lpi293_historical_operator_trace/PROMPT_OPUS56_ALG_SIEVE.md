# Deterministic C11 Exact Algebraic-Invariant Fingerprinting Engine (`hist_alg_sieve.c`)

Our 24-tag bitmask matcher (`hist_op_matcher.c`) proved an important statistical baseline: coarse 24-bit hand-assigned text labels cannot survive Holm-Bonferroni correction (`0` significant pairs at `B = 1,000,000`), because text labels do not capture the actual algebraic structure of the polynomials, recurrences, and symmetric matrices involved.

Build a **second, deeper deterministic ISO C11 engine (`hist_alg_sieve.c`)** that computes **exact, coordinate-free algebraic fingerprints directly from integer polynomial coefficients, symmetric integer matrices, and finite-difference sequences** in pure C11, compares historical objects against modern pure-mathematics objects using their true algebraic DNA, and verifies exact byte-for-byte reproducibility across `-O3` and `-O0 -fsanitize=address,undefined`.

## Scope & Paths
- Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/`
- Deliverables:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json` (structured input dataset of `>= 28` exact integer algebraic objects: `>= 18` classical historical polynomials/matrices/sequences + `>= 10` modern pure-mathematics polynomials/matrices/sequences, all with exact integer coefficients / integer matrices — NO floating point in the input!)
  2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/hist_alg_sieve.c` (standalone ISO C11 + libc only, zero external dependencies!)
  3. Compiled binaries `hist_alg_sieve` (`-O3 -Wall -Wextra -Werror -pedantic`) and `hist_alg_sieve_san` (`-O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined`)
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALG_SIEVE_RESULTS.json`
  5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_OPUS56_ALG_SIEVE.md` (strictly `<= 22` lines)

## Part 1: Exact Integer Algebraic Dataset (`ALGEBRAIC_OBJECTS_PURE_MATH.json`)
Create a clean JSON file with two arrays (`historical_objects` and `modern_objects`), each entry containing `id`, `group` (`"historical"` or `"modern"`), `scholar_or_domain`, `century_ce` (or `21`), `kind` (`"poly"`, `"sym_matrix"`, or `"sequence"`), and exact integer payload:
- **For `"poly"`:** `"coeffs": [c_0, c_1, ..., c_d]` representing $\sum_{k=0}^d c_k x^k \in \mathbb{Z}[x]$ (degree `d <= 12`).
- **For `"sym_matrix"`:** `"dim": n` (`n <= 9`) and `"entries": [...]` (exact integer $n \times n$ symmetric matrix; the C engine will compute its exact characteristic polynomial $\det(\lambda I - M) \in \mathbb{Z}[\lambda]$ via Faddeev-LeVerrier or Berkowitz in exact `__int128` integer arithmetic, PLUS trace moments and Sylvester leading-principal-minor signs!).
- **For `"sequence"`:** `"terms": [a_0, a_1, ..., a_m]` (`m <= 16` exact integers; the C engine computes exact forward finite differences $\Delta^k a$, vanishing order over $\mathbb{Z}$ and mod primes $p$, and exact Hankel matrix determinant signs / Berlekamp-Massey linear-recurrence degree mod $p$!).

Include concrete, real classical & modern pure-mathematics objects (all verified exact integer representations!):
- **Historical (`>= 18`):**
  - Sharaf al-Din al-Tusi cubic margin polynomial `27 x^2(1-x) - 4` (scaled integer: `[-4, 0, 27, -27]`) and shifted `2(3s-1)^2(6s+1)`
  - Omar Khayyam cubic `x^3 + 2x - 2` and degenerate cusp `x^3 - 3x + 2` (tangent conic double root!)
  - Ibn al-Haytham reflection quartic & its Ferrari cubic resolvent (mod-3 irreducible case from `bayt-al-hikma` / `hist0ria` — inspect `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma` and `[REDACTED_SECRET:unix_home_path]/Projects/hist0ria` if you want the exact integer polynomials already recorded there!)
  - al-Kashi trisection cubic for `sin(1 deg)` (integer scaled `4x^3 - 3x + c` / Chebyshev `T_3`) and `sin(3 deg)`
  - Kamal al-Din al-Farisi rainbow caustic fold polynomial (derivative root / cubic fold)
  - Nasir al-Din al-Tusi 4x4 Walsh/Hadamard character matrix and 2x2 planar couple rotation-projection block
  - Madhava-Nilakantha rational remainder denominator polynomials (`4n`, `4n^2+1`, `4n^3+5n`, `16n^4+56n^2+9`!)
  - Shen Kuo stacked-sum sequence (`1, 4, 10, 20, 35, 56, 84, 120, ...` tetrahedral / pyramidal sums)
  - Ibn al-Haytham `k=4` power-sum sequence (`sum j^4`: `0, 1, 17, 98, 354, 979, ...`)
  - al-Karaji / al-Samawal binomial & reciprocal Laurent polynomial witnesses
  - Abu al-Wafa al-Buzjani regular-polygon chord polynomials (`cos(2pi/7)` minimal cubic `8x^3 + 4x^2 - 4x - 1`, `cos(2pi/9)` cubic `8x^3 - 6x + 1`)
  - Plimpton 322 Pythagorean triple quadratic/reciprocal ratios
  - Minggatu Catalan sequence (`1, 1, 2, 5, 14, 42, 132, 429, 1430, ...`)
  - Wasan / Japanese cyclic polygon inradius polynomial
  - Thabit ibn Qurra amicable / `n=3` polynomial witness
  - al-Kindi doubling metric distance matrix (tree vs `C_4` cycle 4x4 distance matrices!)
- **Modern Pure-Math (`>= 10`):**
  - Square incentre Gram matrix (`IncentreSq`, scaled integer `8*G` with spectrum `(3, 3, 2)`, `tau = -1` axial cusp!)
  - Universal rank-3 heptagon cone Gram matrix (scaled integer `4*G` with spectrum `(2, 1, 1)`, `tau = +1` axial cusp!)
  - `2K_2`-conditioned Clebsch rank-3 Gram block (`9*G_B`, spectrum `(4, 3, 2)`, singular median `D = 0`!)
  - `K_{1,4}` apex Gram matrix (`3*I`, triple root `s = (1/3, 1/3, 1/3)`)
  - 4D rank-4 axial `3+1` and `2+2` trace-one Gram matrices (scaled integer!)
  - Maxwell `6 -> 4` caustic boundary polynomial (quartic/cubic discriminant fold!)
  - `CP_5` / Horn copositive 5x5 symmetric matrix (known `DNN \ CP` witness!)
  - Finite-difference `Delta_t^b` polynomial sequence mod `p = 5, 7`
  - Odd-girth extremal blowup adjacency/spectrum matrix (`C_5` and `C_7` adjacency matrices!)
  - Union-closed extremal lattice incidence matrix

## Part 2: Deterministic C11 Algebraic DNA Fingerprinter (`hist_alg_sieve.c`)
Write pure ISO C11 (`-std=c11 -O3 -Wall -Wextra -Werror -pedantic`) with ZERO floating-point in any algebraic computation (use exact `int64_t` / `__int128` and exact modular arithmetic mod primes!):
1. **Characteristic Polynomial Engine (for `"sym_matrix"`):** Compute exact integer characteristic polynomial $P_M(x) = \det(xI - M) \in \mathbb{Z}[x]$ via exact integer Faddeev-LeVerrier or Berkowitz algorithm (verify `P_M(M) == 0` via Cayley-Hamilton in `--self-test`!). Also compute exact trace-centered cubic invariants `(r^2, D, 4r^6 - D^2)` for `dim == 3` and quartic discriminant sign for `dim == 4`!
2. **Exact Modular Distinct-Degree Factorization (Frobenius Cycle-Type DNA) mod 12 Odd Primes:**
   - For EVERY polynomial (`"poly"` directly, OR characteristic polynomial of `"sym_matrix"`), reduce $f(x) \bmod p$ for the 12 primes $p \in \{3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41\}$.
   - Compute exact square-free decomposition $\gcd(f, f') \bmod p$ (detecting exact ramified primes dividing the discriminant!) AND exact distinct-degree factorization using repeated squaring $x^{p^k} \bmod (f, p)$ and polynomial $\gcd$!
   - Record the exact sorted partition of irreducible factor degrees at each prime $p$ (the **Frobenius cycle type** $\sigma_p \in \mathrm{Conj}(S_d)$!) and the aggregate **Galois Cycle-Type Distribution Vector** (fraction/counts of split, 1-root, 2-cycle, 3-cycle, irreducible, ramified primes across the 12 primes)!
   - Notice what this discovers automatically in C: ANY two polynomials with the same Galois group (e.g., `S_3`, `A_3 = C_3`, `D_4`, `S_4`, `C_2`, degenerate double-root cusp!) share the EXACT Frobenius cycle-type spectrum AND identical square-free / ramification structure, completely invariant under coordinate scaling and linear shifts $x \mapsto a x + b$!
3. **Exact Sturm / Bezoutian Real-Root & Multiplicities Signature (in exact integer primitive-PRS arithmetic):**
   - Compute the exact primitive Sturm sequence of $f(x) \in \mathbb{Z}[x]$ using exact `__int128` pseudo-division + primitive content reduction (zero floats!) to obtain exact `(degree, distinct_real_roots, repeated_root_degree = deg(gcd(f, f')), sign_changes_at_neg_inf, sign_changes_at_pos_inf, is_all_real_rooted)`.
   - Notice: a double-root tangency cusp (like Khayyam's cusp, Sharaf al-Din al-Tusi's extremum, `IncentreSq` `tau=-1`, and Heptagon `tau=+1`) has `deg(gcd(f, f')) >= 1` and `is_all_real_rooted = true` — detected with **100% mathematical certainty in C**!
4. **Exact Finite-Difference & Modular Hankel-Rank Engine (for `"sequence"` and polynomial value tables):**
   - Compute exact forward differences $\Delta^k a_0$ for $k = 0..8$ over $\mathbb{Z}$ AND exact vanishing order $\min k: \Delta^k a \equiv 0 \pmod p$ for $p \in \{3, 5, 7, 11\}$.
   - Compute exact Berlekamp-Massey minimal linear-recurrence degree mod $p \in \{101, 103, 107\}$ (distinguishing polynomial sequences, rational Pade/Fibonacci recurrences, and non-linear/Catalan sequences like Minggatu!).
5. **Coordinate-Free Exact Algebraic Matching + Permutation Null (`B = 10000`):**
   - Represent every object by a canonical deterministic **Algebraic DNA Vector** (pure integers):
     `[effective_degree, repeated_root_deg, real_root_count, all_real_flag, galois_split_count, galois_irred_count, galois_ramified_count, galois_partial_count, exact_frobenius_profile_hash, finite_diff_order_Z, hankel_rec_deg, sym_matrix_psd_flag, cubic_cusp_flag]`
   - Compute exact coordinate-free **Algebraic DNA Match Score** (exact integer distance + exact Galois-profile cosine/L1 match + structural-isomorphism class!) across all `(historical_i, modern_j)` pairs AND run a **deterministic permutation null (`B = 10,000`, `splitmix64`, Holm-Bonferroni)** shuffling object pairings to see whether **exact algebraic DNA achieves true Holm-Bonferroni significance (`p_holm <= 0.05`)** where coarse 24-bit text labels got `0`!
   - Output BOTH exact algebraic matches (isomorphic algebraic DNA!) AND exact **1-degree-lift / Galois-extension pairs** (e.g., cubic cusp $\to$ quartic caustic, 3x3 axial Gram $\to$ 4x4 Gram, degree-3 recurrence $\to$ degree-4 recurrence)!

## Build, Determinism Parity, and Receipt
1. Compile BOTH:
   - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_alg_sieve hist_alg_sieve.c`
   - `gcc -std=c11 -O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined -o hist_alg_sieve_san hist_alg_sieve.c`
2. Run `--self-test` on BOTH binaries (must verify Cayley-Hamilton `P_M(M) == 0`, exact Sturm root counts on known cubics/quartics, exact distinct-degree factorization on `x^3 - 2`, `x^3 - 3x + 1` [`C_3` Galois!], `x^3 - 3x + 2` [double root cusp!], `x^4 + 1` [splits mod all primes!], and exact finite-difference vanishing orders).
3. Run 3x reproducibility check (2x `-O3`, 1x `-O0 + ASan/UBSan`) on `ALGEBRAIC_OBJECTS_PURE_MATH.json` -> verify **exact byte-for-byte identical SHA-256** of both stdout AND `ALG_SIEVE_RESULTS.json`! Clean up any temp copies.
4. Keep ALL deliverables free of em/en dashes, `/home/` paths, and internal tracking tags (`LPI-`, `SOP-`, `EXP-`).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_OPUS56_ALG_SIEVE.md` (**strictly `<= 22` lines**) reporting:
   - Build flags, 0 warnings, 0 ASan/UBSan errors, `--self-test` PASS
   - Byte-identical SHA-256 across 2x `-O3` & 1x `-O0+ASan/UBSan` + wall time in ms
   - Object counts (`H` historical, `M` modern, `H*M` pairs), Holm-significant algebraic DNA matches (`p_holm <= 0.05` — compare directly vs `0` for coarse text tags!)
   - Top 6 Exact Algebraic DNA Matches & Top 4 Exact Lift-Gap Pairs (1 crisp line each with Galois profile / cusp flag / exact `p_holm`!)
   - SHA-256 of `hist_alg_sieve.c`, `ALGEBRAIC_OBJECTS_PURE_MATH.json`, and `ALG_SIEVE_RESULTS.json`.
