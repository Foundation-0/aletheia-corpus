# LPI-283-G1 (GREEN Pure Extremal Graph Theory): Erdos #23 Odd-Girth k = 5 Four-Colour Lift (c_min(5) = 4 -> D_2 <= N^2/121)

**Domain:** Pure extremal graph theory (bipartite edit distance `D_2(G)` of graphs with odd girth `>= 2k + 1`, blow-ups of `C_{2k+1}`, exact rational Cauchy-Schwarz / Razborov flag / edge-colouring certificates).

## Existing Local Context to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/`:
- `probe_erdos23_neighbors.py` (our verified exact rational certificates for `k = 3` `D_2 <= N^2/49`, `k = 4` `D_2 <= N^2/81`, `O(eps^{1/3} N^2)` stability, and the sharp 3-point colour barrier `c_min(k) = ceil((2k-1)/3)`)
- `ERDOS23_NEIGHBORS_CERT.json`
- `paper.md` (especially Section 8 & Section 9 on the `k = 4` three-colour lift and the `k = 5` open frontier)

## Exact Unlock & Scientific Objective
For `k = 4` (odd girth `>= 9`, forbidding `C_3, C_5, C_7`), our verified certificate uses `c_min(4) = 3` colours (`{0, 1, 2}`) to prove `D_2(G) <= N^2/81` (attained by balanced blow-ups of `C_9`).
Crucially, our sharp 3-point colour barrier `c_min(k) = ceil((2k - 1)/3)` proved that at **`k = 5`** (odd girth `>= 11`, forbidding `C_3, C_5, C_7, C_9`), **4 colours (`{0, 1, 2, 3}`)** ALREADY forbid `C_9` (via `(3, 3, 3) = 9`, whereas `c = 3` fails since `2 + 2 + 2 = 6 < 9`), slashing the colour-space dimension from 5 down to 4!

Your goal is to attack **`k = 5` (`D_2(G) <= N^2/121`, attained by balanced blow-ups of `C_{11}`)** using this 4-colour `{0, 1, 2, 3}` neighbourhood-partition / flag-SOS framework:
1. **Construct & Test the 4-Colour `k = 5` Rational Certificate:**
   - Extend the exact 3-colour `k = 4` framework from `probe_erdos23_neighbors.py` cleanly to `k = 5` with `4` colours (`{0, 1, 2, 3}`, forbidding all odd cycles `C_3, C_5, C_7, C_9`).
   - Either:
     - **(Route A — Full `k = 5` Breakthrough Proof):** Construct a verified **exact rational (`Fraction`)** quadratic-form / SOS / flag-Cauchy-Schwarz certificate proving `D_2(G) <= N^2/121` for every `N`-vertex graph of odd girth `>= 11` (with explicit nonnegative multipliers, exact positive-semidefinite Cholesky/LDL^T certificate over `Q`, tightness on balanced `C_{11}` blow-ups, AND tamper tests rejecting corrupted weights!), **OR**
     - **(Route B — Exact Sharp Obstruction or Improved `k = 5` Bound):** If the 4-colour local basis `{0, 1, 2, 3}` alone cannot close `N^2/121`, compute the exact sharp best rational constant `c_4col` achievable in the 4-colour basis, construct the **exact dual extremal graph / fractional feasible witness** attaining `c_4col > 1/121` (explaining mathematically *why* 4 colours leave a gap and what minimal extra flag/colour constraint closes `1/121`), AND prove any tightened upper bound `D_2(G) <= c_4col * N^2` with an exact rational certificate!
2. **Exact-Rational Python Verifier (`verify_erdos23_k5_4col.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/verify_erdos23_k5_4col.py` using ONLY exact arithmetic (`int`, `fractions.Fraction`), ZERO floating-point claims for the proof, ZERO bare `assert`s (`raise RuntimeError(...)` on failure), including adversarial tamper tests (corrupting weights/multipliers/PSD blocks must fail cleanly!).
   - Must pass all 3 R4 parity modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with bit-identical stdout SHA-256.
3. **Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/`):**
   - `REPORT_LPI283_G1_ERDOS23_K5.md` (complete proof or exact obstruction/tightened bound, explicit comparison to `k = 3, 4` and `C_{11}` blow-ups, honest novelty tag `N0`/`N1`/`N2`)
   - `RECEIPT_LPI283_G1.md` (**strictly <= 30 lines**: Verdict, exact rational constant proved, tamper-test counts, exact check counts, verifier SHA-256, 3-mode R4 stdout SHA-256, next unlock)
   - `verify_erdos23_k5_4col.py` (and `ERDOS23_K5_CERT.json` if a rational certificate is produced).
