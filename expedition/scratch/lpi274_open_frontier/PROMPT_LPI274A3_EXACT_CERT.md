You are executing **Round 3 (`LPI-274A3`: Exact Zero-Float Step 6 Certification + Full Journal-Grade Manuscript)** inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer` (do NOT inspect parent directories or use web search).

## Blinded Independent Referee Outcome (HUGE WIN!)
An independent cross-family mathematical referee audited your entire 6-step proof (`gap_2(G) > 2 - sqrt(2)` for every non-split graph `G`) and **independently reproduced your exact search totals to the single graph (`887,428 / 887,428`, empty frontier at `m = 43`, min non-split gap `0.610054131486...`)**, finding **NO counterexample and NO fatal algebraic or combinatorial flaw!**

The referee returned `FIXABLE_GAPS_FOUND` with **5 exact items** required to upgrade this to a **publishable, zero-gap, certified `N2` computer-assisted proof**:

### Required Fix 1: Replace Floating-Point Pruning & Gap Certification with 100% Exact Zero-Float Certification (`work/bfs_exact.cpp`)
- Notice why this is critical: the referee proved `H = C_8` has `8 - S_2(C_8) = 2 - sqrt(2)` (exact mathematical margin ZERO!) and found a rejected candidate at `m = 19` only `~1.89730e-5` above the cutoff. Double-precision Jacobi alone CANNOT certify pruning!
- **Exact Symmetric Integer Sylvester-Inertia Trick (Zero Square Roots, Zero Floats in Trust Base!):**
  For a twin-class weighted graph with `c` classes, multiplicities `m_i >= 1`, `0/1` adjacency `A_{ij}`, and degrees `d_i = sum_j A_{ij} m_j`:
  - The equitable quotient matrix `R_{ii} = d_i, R_{ij} = -m_j` (for `i ~ j`) has the exact same eigenvalues as the symmetric quotient `M`.
  - Left-multiplying by `D_m = diag(m_1, ..., m_c)` gives the **SYMMETRIC PURE-INTEGER MATRIX** `K = D_m R`:
    `K_{ii} = m_i * d_i`, `K_{ij} = -m_i * m_j` (for `i ~ j`), `0` otherwise!
  - By Sylvester's law of inertia on the symmetric generalized pencil `(K, D_m)`: for ANY rational `q = p / r` (`r > 0`), the integer symmetric matrix `M(q) = p * D_m - r * K` satisfies:
    - `n_neg(M(q)) == # { eigenvalues of R strictly greater than q }`!
    - `n_neg(M(q)) + n_zero(M(q)) == # { eigenvalues of R >= q }`!
  - Use **exact integer fraction-free Bareiss / exact rational `LDL^T`** (or exact `int128` / multiprecision `BigInt` / exact `__int128` with strict overflow detection — if ANY pivot calculation could overflow `int128`, fall back to exact multiprecision or **CONSERVATIVELY RETAIN** the graph and abort/flag if uncertified!) on `M(q)` (handling `1x1` and `2x2` Bunch-Kaufman symmetric pivots cleanly if a zero diagonal pivot ever arises!).
  - **Untrusted hint + Certified exact upper bound `U = u_1 + u_2` on `S_2(H)`:**
    1. Use fast Jacobi ONLY as an untrusted hint to estimate `lambda_1(R), lambda_2(R)` (and hence `u_1 = ceil(lambda_1 * Q + eps) / Q`, `u_2 = ceil(lambda_2 * Q + eps) / Q` with e.g. `Q = 10^6` or refined `Q = 10^9` when close to the boundary!).
    2. **Certify `lambda_1(R) < u_1`** iff `M(u_1)` has `0` negative and `0` zero pivots (`PD`!).
    3. **Certify `lambda_2(R) < u_2`** iff `M(u_2)` has `<= 1` negative and `0` zero pivots (or `n_neg + n_zero <= 1`)!
    4. Combine certified `(u_1, u_2)` with the EXACT integer repeated-degree eigenvalues `d_i` (each occurring `m_i - 1` times, at most 2 copies needed!) to get a **100% MATHEMATICALLY PROVED RATIONAL UPPER BOUND `U = p_U / q_U >= S_2(H)`**!
    5. **Exact integer pruning test (`m - U > 2 - sqrt(2)`):**
       Let `r = 2 + U - m`. Prune `H` ONLY IF `r <= 0` OR (`r > 0` AND `r^2 < 2`, i.e., `num(r)^2 < 2 * den(r)^2` in exact integer arithmetic!).
       If `H` is NOT certified prunable (e.g., `C_8` with `m - S_2 = 2 - sqrt(2)`!), **RETAIN `H`**! (For very close rejected candidates like `m = 19` with margin `1.89e-5`, refine `Q` up to `10^8` / rational bisection so you either certify pruning rigorously OR retain it — NEVER prune uncertified!)
    6. **Exact certification of EVERY retained non-split graph:**
       For every retained non-split graph `H`, certify `m + 3 - U > 2 - sqrt(2)` (i.e. `(U - m - 1)^2 < 2` or `U - m - 1 <= 0` in exact integer arithmetic!) and **ABORT with non-zero exit** if ANY retained non-split graph fails exact certification, if any overflow occurs without exact fallback, or if the terminal frontier is nonempty!
  - Fix the C++ reproducibility hygiene item: value-initialize ALL `W` and `C` structs (`W g{}; C c{};`) so zero uninitialized tail bytes exist!
  - Compile with `g++ -O3 -std=c++20 -Wall -Wextra -Werror work/bfs_exact.cpp -o work/bfs_exact`, run `work/bfs_exact 29 11 5 80 > work/cert_exact.txt`, and verify `rc=0`, empty frontier, `0` uncertified prunings, `0` uncertified non-split graphs, and exact certified per-level counts & canonical frontier digests!

### Required Fix 2: Complete Self-Contained Journal-Grade Proof Manuscript (`PROOF_NONSPLIT_BROUWER_K2.md`)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/brouwer/PROOF_NONSPLIT_BROUWER_K2.md` incorporating EVERY derivation requested by the referee:
- Full self-contained Steps 0-6:
  - Step 0: Heredity via Ky Fan + HMT (2010), including zero-padding for subgraphs/isolates.
  - Step 1: Disconnected graphs (`>= 2` nontrivial components -> `gap_2 >= 1`).
  - Step 2: `d_3 <= 5` via 7 nonempty neighborhood types & exact 81 count patterns (`42, 23, 11, 4, 1`), exact minimum `> 0.74181`.
  - Step 3: Complete general spectral derivation for two-hub graphs (`a=c=0` `K_{2,t}` treated explicitly; exact characteristic polynomials `s(s-1)^{a-1}(s-2)^{t-1} g(s)` and `-s(s-1)^{a+c-2}(s-2)^{t-1} h(1-s)`; interlacing `mu_2 >= min(a+t, c+t) >= 2` proving leading pair belongs to residual factor; sign counts at `0, 1, 2`; monotonicity `(a-w)/(a+y)` reducing to `(1,2)`; `a=c=1` explicit quadratic bounds; `Q_{p,0}` limit `2 - sqrt(2)` citing Zheng-Chang-Li Lemma 3.3).
  - Step 4: `d_2 >= 12` citing Li-Pan (Theorem 4.2, `mu_2 >= d_2` for all connected `n >= 3`), Bessel projection bound `sum x_{k,i}^2 <= d_i / (d_2 - d_3)^2`, `tr(P L_e) <= 20/49`, `gap_2(G) >= gap_2(G_0) + 29r/49 > 2 - sqrt(2)` with zero circularity.
  - Step 5: `d_2 <= 11, d_1 >= 30` with FULL derivations: entrywise absolute matrix `D_B + D + A_B` weighted by `d_i = d_G(i)` proving `theta <= 16`; exact Schur complement `mu - d = z^T (mu I - A)^{-1} z <= d/mu + z^T A z / (mu(mu - theta)) < 1 + (d+b)/(d(d-theta))` with `z^T A z = d + e_B(N(v), B \ N(v)) <= d + b`; full classification of `V = b + 2 - theta` (multiple components / cycles `V >= 1`, non-star trees `q >= 6` via `k + (q-1)/k <= q - 1 + 1/(q-2)` giving `V >= 3/4`, `q=5`, `P_4`, stars with `s >= 3` leaves `V >= (s+2-sqrt(s^2+4))/2`, and `b >= 17` handled via `V - error >= b - 14 - (30+b)/420` strictly increasing in `b`!).
  - Step 6: Exact symmetric integer Sylvester-inertia certificate specification, per-level counts, certified minimum non-split gap, exact witness & replay commands.
  - Honest Law-4 scope note (provisional `N2` pending wider literature check; `k >= 3` lower bound open).
- Zero em dashes (`U+2014`) or en dashes (`U+2013`), zero internal IDs (`LPI-*`, `SOP-*`), zero host paths, pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes PROOF_NONSPLIT_BROUWER_K2.md` with `0F/0W`!

### Required Fix 3: Repair `test_nonsplit_gap.py` & Receipts
- Make `test_nonsplit_gap.py` resolve paths cleanly relative to `Path(__file__).resolve().parent` (supporting both `work/bfs_exact.cpp` and `bfs_exact.cpp` cleanly), verify SHA-256 of `work/bfs_exact.cpp` and `work/cert_exact.txt`, independently re-certify `C_8` (exact zero-margin boundary!), the near-boundary `m=19` case, and the certified global minimum non-split graph in pure exact `Fraction` Python, and pass 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) with `rc=0`, empty stderr, byte-identical stdout!
- Confirm `BrouwerSharpBounds.lean` still compiles `rc=0` on Lean 4.37.1 and 4.36.0 with zero `Classical.choice`.
- Update `REPORT_LPI274A2_NONSPLIT_JOIN.md` (or write `REPORT_LPI274A3_CERTIFIED.md`) with exact SHA-256s, certified Step 6 stats, and `apros` receipt!
