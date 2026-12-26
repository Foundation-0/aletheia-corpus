# Braid B Finisher: Verify 6-Point Clebsch Cut, Finalize Report & Receipt

You are finishing Braid B (`C4` pricing/column-generation oracle x `C1` Erdős #23 Clebsch `3/64` wall + copositive cone duality) in the current working directory.

## Critical Instruction: Reuse Existing Work!
A prior run already made the core discovery ("a six-point cut that recovers the true Clebsch minimum of 1/32, conditioning the four roots on inducing two disjoint edges") and already wrote `verify_braid_b_exact.py`, `six_flag_squares.json`, and artifacts in `exploration/`.
Do NOT redo the heavy search from scratch unless a bug in `verify_braid_b_exact.py` requires a targeted fix!

## Required Steps
1. Inspect `verify_braid_b_exact.py`, `six_flag_squares.json`, and `exploration/` to see every exact theorem, rational bound, Clebsch `1/32` cut, ghost graph (if any below `3/64`), and cone-duality test already established.
2. Check `verify_braid_b_exact.py` for strict R4 compliance:
   - Zero bare `assert` statements (replace any with explicit `if not ...: raise RuntimeError(...)`).
   - Exact rational arithmetic (`fractions.Fraction` / `int`) for the final certificate verification and Clebsch check.
   - Built-in tamper checks (at least 4-6 distinct failure modes rejected cleanly).
   - Zero `__pycache__` created (`PYTHONDONTWRITEBYTECODE=1`).
3. Run `verify_braid_b_exact.py` under all 3 strict R4 modes and verify BIT-IDENTICAL stdout + SHA-256:
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_braid_b_exact.py` (or `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` if numpy/scipy is imported; note exact python used in receipt)
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B verify_braid_b_exact.py`
   - `PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error verify_braid_b_exact.py`
   If the script has any minor bug, fix it cleanly and re-run all 3 modes until bit-identical and `rc=0`.
4. Write `BRAID_B_PRICING_CLEBSCH_CONE.md` in crisp, direct technical prose (ZERO em/en dashes `—`/`–`, ZERO `[REDACTED_SECRET:unix_home_path]` host paths, ZERO internal tracking IDs like `LPI-*`, `SOP-*`, `Cluster *`, `Track S*`, `KG-*`, ZERO private repo names):
   - Exact problem statement & the Clebsch `3/64` wall on Erdős #23 (triangle-free $C_5$-blowup vs Clebsch $1/32$ obstruction).
   - The new 6-point cut (conditioning 4 roots on inducing two disjoint edges) and exact algebraic proof/certificate recovering Clebsch's true `1/32` minimum.
   - Exact new 6-point Erdős #23 lower bound from pricing/column-generation (exact rational value, comparison vs `1/25 = 0.04` and Clebsch `3/64 = 0.046875`, and whether a new non-Clebsch ghost graph emerges strictly below `3/64` or at a new ceiling).
   - Exact cone-duality verdict linking the pricing cut oracle to the rank-3 / `DNN \ CP` copositivity obstruction (explicitly distinguishing proved equivalences from honest disanalogies or obstructions).
   - Reproducibility section with exact 3-mode R4 commands and stdout SHA-256.
5. Write `RECEIPT_BRAID_B.md` (STRICTLY <= 22 lines) summarizing:
   - Exact Clebsch cut result (`3/64 -> 1/32` or exact rational verified)
   - Exact new 6-point Erdős #23 bound & new ghost graph status
   - Exact cone-duality verdict vs `DNN \ CP`
   - 3-mode R4 parity status, tamper count, and stdout SHA-256
   - SHA-256 hashes of `verify_braid_b_exact.py`, `six_flag_squares.json`, and `BRAID_B_PRICING_CLEBSCH_CONE.md`
6. Remove any `__pycache__` directories before exiting.
