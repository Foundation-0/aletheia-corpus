# Ruthless Independent Pure-Mathematics Referee Audit: Claimed Improvement of Folded-Seam Upper Bound to $C_{4c} \le 2.504481$ (Rate $580733/1000000$)

You are a skeptical, world-class additive-combinatorics and analytic-number-theory referee auditing a claimed STRICT IMPROVEMENT over the prior folded-seam upper bound $C_{4c} \le 2.5049$ (rate $3629/6250 = 0.580640$) to **$C_{4c} \le 2.504481$ (rate $580733/1000000 = 0.580733$)** in `REPORT.md` and `verify_erdos142_folded_seam.py` in the current read-only directory.

CRITICAL RULE: Read EVERY line of BOTH `REPORT.md` and `verify_erdos142_folded_seam.py` in full (using bounded slices if needed — zero skipped sections!).

Start your report with the single-line header:
`VERDICT: PASS | PASS_WITH_FIXES | REJECT | P0: <n> | P1: <n> | P2: <n>`

Be RUTHLESS on every single potential failure mode of a claimed record bound:
1. **Exact Definition & Convention Match:** Verify that the problem definition, functional $C_{4c}$ (exact link between rate $\rho$ and limiting binary coefficient $2 / (1 - \dots)$ or exact Behrend/Elkin/Green–Wolf/folded-seam transfer formula), and folded integration domain match the exact standard problem (Erdős #142 / 3-AP-free or 4-AP-free / Behrend-type density constant) with ZERO hidden rescaling, factor-of-2 drift, or altered normalization!
2. **Every Inequality Direction & Rigorous Remainder/Rounding Audit:** Check EVERY inequality direction (`<=` vs `>=`), every rational enclosure of logarithms/integrals/tail bounds, every boundary polygon (`22` folded integration polygons), and every ordinary certificate interval (`1,168` intervals)! Is there ANY uncertified floating-point step, neglected boundary/corner term, sign error, monotonicity assumption without proof, or interval-coverage gap between adjacent cells?
3. **Proof of Folded-Seam Decomposition & Polygon Integrals:** Independently verify the exact algebraic formulas for the folded integration polygons, piecewise regions, and residual terms (`terms x10^12`, `residuals x10^12`), checking by hand whether the sum of terms genuinely certifies `580733/1000000` and `2.50448090870 < 2.504481`!
4. **Verifier Completeness & Code-to-Prose Fidelity:** Does `verify_erdos142_folded_seam.py` genuinely verify EVERY inequality required by the theorem in `REPORT.md` using 100% exact `int`/`Fraction` arithmetic (zero floats, zero tautological checks, zero hardcoded unverified magic numbers)?
5. **Novelty & Scope Classification:** Classify every finding strictly as `P0` (invalidates the claimed `2.504481` record!), `P1` (material gap in proof or certificate requiring repair before claiming record), or `P2` (minor tightening), with exact `file:line` citations!
