# LPI-283-G1-R2 (Finisher): Erdos #23 Odd-Girth k = 5 Four-Colour Flag-SOS Certificate (D_2 <= N^2/121)

**Domain:** Pure extremal graph theory (bipartite edit distance `D_2(G)` for graphs with odd girth `>= 11`, blow-ups of `C_{11}`, exact rational Razborov flag-algebra / Cauchy-Schwarz certificates).

## Resume From Existing Work Directory (DO NOT REDO FROM SCRATCH!)
Your previous run already built and compiled a fast working pipeline inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/work/`:
- `gen2.cpp`, `gen2.so` (fast C++ coloured flag generator)
- `lift2.py`, `b2.py`, `b3.py`, `bis.py`, `lab.py`, `cnt.py`
- `b2_454.log`: already showed `level 4: H=461 blocks [26,14,20,22,26,14,20,22,12]` with `n4 k5 nc4 120.0 t=+7.064e-10` and `n4 k5 nc4 121.5 t=-6.329e-11`!
- `cnt.log`: already showed `n=4 k=5 nc=5` has `H=1359` in `0.0s`, and `n=5 k=5 nc=4` has `H=7552`!
- Reference context: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/alphaxiv_package/probe_erdos23_neighbors.py` and `ERDOS23_NEIGHBORS_CERT.json`.

## Time-Boxed Finisher Plan (CRITICAL: Budget time so ALL final files are written cleanly!)
You have 900s total. Do NOT spend >350s exploring; inspect `work/` first, pin down the exact constant, round to an exact rational certificate, verify in all 3 R4 modes, and write all deliverables with >=200s to spare!

1. **Pin Down the Exact `n=4, k=5, nc=4` Flag-SDP Threshold Around `121`:**
   - Check the exact meaning of `120.0` / `121.0` / `121.5` in `b2.py` and `bis.py` (confirm the sign convention and whether `t >= 0` at `c = 121` proves `D_2(G) <= N^2/121` — or verify rigorously if any slack / missing forbidden motif remains!).
   - **Check soundness rigorously (Law 3):** Verify that every valid `N`-vertex graph of odd girth `>= 11` admits a legal `4`-colouring (`{0,1,2,3}`) satisfying ALL forbidden-pattern exclusions encoded in `gen2.cpp`/`lift2.py`! Watch out for subtle soundness bugs (e.g., whether a BFS-distance-from-edge or minimum-bipartition-cut colouring can actually omit a forbidden pattern, or whether `nc=4` holds for ALL odd-girth `>= 11` graphs vs a subclass). Prove the soundness lemma explicitly!
   - Test `c = 121` directly (and bisect `120.0..121.5` to `1e-9` precision).
   - **Route A (Full `k = 5` Breakthrough Proof — `D_2(G) <= N^2/121`):** If `c = 121` is strictly/exactly feasible AND the 4-colour encoding is 100% sound for ALL graphs of odd girth `>= 11`, round the dual SDP solution (projecting onto the exact rational nullspace of the `C_{11}` balanced blow-up slack equations, just like `k=3,4`) to produce a **100% exact rational (`Fraction`) PSD (`LDL^T`) + nonnegative slack certificate** in `ERDOS23_K5_CERT.json` proving `D_2(G) <= N^2/121`!
   - **Route B (Tightened Bound or Exact Obstruction):** If `n=4, nc=4` stops strictly below `121` (e.g. `120.x`) OR if a subtle soundness gap requires `nc=5` (`H=1359`, already generated in `0.0s`!), either close `c = 121` with `nc=5` (`H=1359`) OR round the sharpest sound rational constant `c_sound` achievable + exhibit the exact rational dual/extremal witness showing why the relaxation stops there!

2. **Exact-Rational Zero-Float Verifier (`verify_erdos23_k5_4col.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/verify_erdos23_k5_4col.py` using ONLY exact arithmetic (`int`, `fractions.Fraction`) for the proof check (ZERO float claims for the proof, ZERO bare `assert`s — `raise RuntimeError(...)`).
   - Must independently regenerate the flag multiplication tables (or verify every flag-density identity directly from scratch), check exact `LDL^T` (`D_i >= 0`) on every PSD block over `Q`, check every linear slack `>= 0`, verify exact tightness (`slack = 0`, `D_2 = N^2/121`) on balanced `C_{11}` blow-ups, and run >= 5 adversarial tamper tests (corrupting a matrix entry, multiplier, or target bound MUST raise `RuntimeError`!).
   - Verify all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) produce bit-identical stdout SHA-256!

3. **Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/erdos23_k5/`):**
   - `ERDOS23_K5_CERT.json` (compact exact rational certificate, strings `"p/q"` or `[p, q]`)
   - `verify_erdos23_k5_4col.py`
   - `REPORT_LPI283_G1_ERDOS23_K5.md` (complete proof including the soundness lemma for the colouring encoding, exact rational constant proved, `C_{11}` tightness, comparison to `k=3,4`, and honest novelty tag `N0`/`N1`/`N2`)
   - `RECEIPT_LPI283_G1.md` (**strictly <= 30 lines**: Verdict, Soundness status, exact rational constant proved, block sizes, exact check counts, tamper-test counts, verifier SHA-256, cert SHA-256, 3-mode R4 stdout SHA-256).
