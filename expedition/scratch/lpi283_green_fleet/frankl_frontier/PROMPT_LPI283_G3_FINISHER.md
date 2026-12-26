# LPI-283-G3-R2 (Finisher): Frankl Union-Closed Sets Conjecture — Sharp Structural / Entropy-Coupling Result & Lean 4 Formalization

**Domain:** Pure extremal combinatorics & finite set-system inequalities (union-closed families `F subset 2^{[n]}`, abundance `p_max(F) >= 1/2`, Gilmer-Chase-Lovett-Alweiss-Huang-Sellke-Cambie entropy coupling).

## Local Context (Inspect Briefly — Budget Time!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/`:
- `REPORT_LPI274C_FRANKL.md`
- `PRIOR_ART_FRANKL_274C.md`
- `FranklUnionClosed.lean`
- `probe_frankl_open.py`

## Time-Boxed Finisher Plan (CRITICAL: Finish All Deliverables Within 900s!)
Your earlier run spent its budget reading and exploring without writing output files. In this 900s finisher run, spend at most 180s inspecting `frankl/`, then execute cleanly and write ALL four deliverables with >=200s to spare!

1. **Choose the Sharpest Mathematically Honest Target Against `PRIOR_ART_FRANKL_274C.md`:**
   - Either:
     - **(Route A — Sharp Structural / Averaging / Coupling Theorem):** Prove a genuinely new, sharp exact-combinatorial or convex-entropy theorem advancing beyond `REPORT_LPI274C_FRANKL.md` (for example: exact multi-set / asymmetric `k`-copy coupling bound under explicit structural constraints such as no 3-set FC-subfamily / bounded minimum set size / exact Frankl-averaging threshold on a concrete open class of lattices, OR exact characterization of all extremal families attaining the sharp threshold in a parameterized coupling family), **OR**
     - **(Route B — Tight Exact Obstruction Certificate):** Prove an exact sharp obstruction theorem showing why a specific natural class of asymmetric `k`-copy entropy inequalities or finite-support linear averaging schemes cannot cross a precise exact algebraic constant (providing the explicit minimal extremal distribution witness + exact rational certificate!).
   - Be 100% honest about prior art from `PRIOR_ART_FRANKL_274C.md` (tag novelty `N0`/`N1`/`N2` strictly; do NOT overclaim).

2. **Exact-Arithmetic Python Verifier (`verify_frankl_frontier.py`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/verify_frankl_frontier.py` using exact `int` / `fractions.Fraction` (and certified rational Taylor/interval brackets if binary entropy `H(p)` is used — ZERO uncertified float assertions, ZERO bare `assert`s; `raise RuntimeError(...)` on failure).
   - Include adversarial tamper tests that verify corrupted witnesses/weights are cleanly rejected.
   - Verify all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) give bit-identical stdout SHA-256!

3. **Standalone Lean 4 Module (`FranklFrontierBounds.lean`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/FranklFrontierBounds.lean` formalizing the core exact algebraic / combinatorial theorem with ZERO `sorry` (check compilation against `lean` if available on PATH or in `[REDACTED_SECRET:unix_home_path]/Projects/math0`, and report compile status and exact axiom list honestly!).

4. **Deliverables (Strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi283_green_fleet/frankl_frontier/`):**
   - `REPORT_LPI283_G3_FRANKL.md`
   - `verify_frankl_frontier.py`
   - `FranklFrontierBounds.lean`
   - `RECEIPT_LPI283_G3.md` (**strictly <= 30 lines**: Verdict, exact theorem/obstruction statement, novelty tag, exact check counts, tamper-test count, verifier SHA-256, 3-mode R4 stdout SHA-256, Lean compile/axiom status).
