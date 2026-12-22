# LPI-283-G3 (GREEN Pure Extremal Combinatorics): Frankl's Union-Closed Sets Conjecture — Exact Coupling & Structural Frontier

**Domain:** Pure extremal combinatorics & information-theoretic set-system inequalities (union-closed families `F subset 2^{[n]}`, abundance `p_max(F) >= 1/2`, Gilmer-Chase-Lovett-Alweiss-Huang-Sellke-Cambie entropy coupling).

## Existing Local Context to Inspect
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/`:
- `REPORT_LPI274C_FRANKL.md`
- `PRIOR_ART_FRANKL_274C.md`
- `FranklUnionClosed.lean`
- `probe_frankl_open.py`

## Scientific Objective
Advance our verified Frankl union-closed frontier in a concrete, mathematically sharp direction:

1. **Structural / Information-Theoretic Attack:**
   - Examine the exact tightness wall of the symmetric/asymmetric 2-copy and `k`-copy entropy coupling (`H(A cup B) >= c * H(A)` where `c -> 0.38234...` / `0.38271...`, plus the exact FC-family / small-set averaging obstructions in `REPORT_LPI274C_FRANKL.md` and `PRIOR_ART_FRANKL_274C.md`).
   - Either:
     - **(Route A — Sharp Structural / Averaging Theorem):** Prove a genuinely new, sharp exact-combinatorial or convex-entropy theorem for a concrete open class of union-closed families (e.g., exact characterization of extremal families near the `1/2` barrier, sharper multi-set coupling bound under explicit structural hypotheses like bounded minimum set size / no 3-element FC-subfamily / exact `k`-copy coupling defect), **OR**
     - **(Route B — Tight Exact Obstruction Certificate):** Prove an exact sharp obstruction showing why a concrete class of asymmetric `k`-copy entropy inequalities or linear averaging weights cannot cross a specific exact algebraic constant (giving the minimal extremal distribution witness + exact rational certificate!).
   - Be 100% honest against `PRIOR_ART_FRANKL_274C.md` (tag novelty `N0`/`N1`/`N2` strictly; do NOT claim to solve full Frankl unless proved without gaps).
2. **Exact-Arithmetic Python Verifier (`verify_frankl_frontier.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/verify_frankl_frontier.py` using exact `int`/`Fraction` (or exact rational interval arithmetic for binary entropy `H(p)` with certified rational upper/lower brackets, ZERO uncertified float assertions and ZERO bare `assert`s — `raise RuntimeError(...)` on failure).
   - Must pass all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with bit-identical stdout SHA-256.
3. **Standalone Lean 4 Theorem Draft (`FranklFrontierBounds.lean`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/FranklFrontierBounds.lean` formalizing the core exact combinatorial / averaging / coupling inequality with ZERO `sorry` (verify compile status honestly).
4. **Deliverables (Strictly Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/`):**
   - `REPORT_LPI283_G3_FRANKL.md`
   - `RECEIPT_LPI283_G3.md` (**strictly <= 30 lines**: Verdict, exact theorem/obstruction statement, novelty tag, exact check counts, verifier SHA-256, 3-mode R4 stdout SHA-256, Lean status)
   - `verify_frankl_frontier.py` & `FranklFrontierBounds.lean`.
