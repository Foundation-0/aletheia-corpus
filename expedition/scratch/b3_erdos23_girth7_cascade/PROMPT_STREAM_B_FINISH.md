# Stream B (Resume & Seal): Finish `k = 4` (`1/81`?) + Lenses `U-2..U-5` + Exact R4 Deliverables

Your previous session already built `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/neighbors_work/` (`gen.cpp`, `gen.so`, `lift.py`, `cuts_80.pkl`, `cuts_80.95.pkl`, `cuts_81.05.pkl`, `o5_43..46.txt`, `o_55.txt`, `venv/`), certified `1/64` and `1/70` numerically for odd girth `>= 9`, and was pushing toward `1/81` right before hitting the 600s timeout!

**CRITICAL TIME-BUDGET DISCIPLINE:**
- Do NOT rebuild `gen.so` or recompute files already cached in `neighbors_work/`. Inspect `lift.py`, `cuts_80.95.pkl`, `cuts_81.05.pkl`, and `o*.txt` FIRST!
- Reserve the LAST 180 seconds strictly for writing and running all 4 final deliverables (do NOT let another long solver run time out without writing the deliverables!).
- Every check in `probe_erdos23_neighbors.py` MUST use exact `int`/`fractions.Fraction` ONLY, ZERO floating-point tolerance checks, ZERO bare `assert`s, and MUST pass `3x -I` bit-identical parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`)!
- ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`) anywhere!

## Exact Finishing Objectives
1. **Lens `U-1` (`k = 4` Odd Girth `>= 9` -> `1/81` & General `k`):**
   - Check immediately what `cuts_80.95.pkl` / `cuts_81.05.pkl` / `lift.py` achieved at `k = 4`!
   - **If the 4-colour 5-point lift (or 5-colour lift) reaches `1/81` (or `81` exact!):** round the dual certificate to **EXACT RATIONALS** (`int` / `Fraction`) and verify EVERY orbit inequality in `probe_erdos23_neighbors.py`! That would be a SECOND historic open conjecture solved (`k = 4` of Furedi-Simonovits Conjecture 14.12: `D_2(G) <= N^2 / 81` for all `{K_3, C_5, C_7}`-free graphs!!).
   - **If `1/81` fails at order 5 (or hits an exact obstruction between `1/70` and `1/81`):** certify BOTH (a) the **sharpest exact rational upper bound `D_2(G) <= N^2 / C_4`** strictly beating `1/49` (e.g. `1/70`, `1/75`, `1/80`, or exact rational `p/q`!) verified in exact `int`/`Fraction`, AND (b) the exact rational obstruction witness showing why the order-5 4-colour lift stops short of `1/81`!
   - Also record your exact `k = 5, 6` order-4/order-5 resonance probe data (`o5_45.txt`, `o5_46.txt`, `o_55.txt`) cleanly!
2. **Lens `U-2` (Dual-Transform Microscope):** Compare 2-cut averaging, 3-colour/4-colour lifts, Hoffman spectral bound (`-2 cos(pi/(2k+1))`), and order-6 flag SDP across `k = 2, 3, 4`.
3. **Lens `U-3` (Eigen-Mode Dissection & `C_7` Uniqueness/Stability):** Inspect tight orbits of our `k = 3` proof (`1/49`) and determine whether slack in our exact certificate yields a uniqueness / quantitative stability statement for `C_7` blow-ups (or identify any non-`C_7` tight modes in the relaxation).
4. **Lens `U-4` (Blemishes-as-Portals — Theorem B Constant Amplification):** Can we push the exact rational `#C_5 <= c N^5 => D_2(G) <= N^2 / 25` threshold strictly beyond `1/60000` (or establish an explicit exact trade-off `D_2(G) <= N^2 / 49 + alpha * (#C_5 / N^3)`) using the `24/1225` slack in our exact `k = 3` certificate? Certify any improvement in exact `int`/`Fraction`!
5. **Lens `U-5` (Antipode Screening + Strict Law-5 Audit):** Exact rational `D_2(G)/N^2` on non-`C_{2k+1}` high-odd-girth graphs (`C_5`, Petersen, Clebsch, `C_7`, generalized Petersen / odd-girth-7 circulants / Coxeter `28`, `C_9`, odd-girth-9 circulants, Mobius ladders) + strict Law-5 verdicts (`EXACT_ISOMORPHISM`, `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`, `REJECTED_VOCAB_SMUGGLING`) for MaxCut/signed-cycle, Brouwer `k = 3`, and binary/ternary quantization.

## Mandatory Deliverables (ALL 4 MUST EXIST ON DISK BEFORE EXIT!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/probe_erdos23_neighbors.py` (3-mode R4 verified!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_NEIGHBORS_CERT.json` (emitted by `probe_erdos23_neighbors.py`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` (complete `U-1..U-5` synthesis + recursive `SOP-27` Why-Peel with T1-T4 sieve + `>= 4` falsifiable open questions, zero em/en dashes)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/NEIGHBORS_SUMMARY.md` (`<= 25` lines receipt for coordinator).
