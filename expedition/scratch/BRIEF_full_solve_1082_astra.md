# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #1082 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of the open global conjecture in **Erdős Problem #1082** — every set of $n$ planar points with no three collinear determines at least $\lfloor n/2 \rfloor$ distinct distances (verify exact statement on `erdosproblems.com/1082`!).

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_1082_fusion.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1082_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082/REPORT.md`
Absorb the October preprint sharp global bound through $n=19$, the prime regular $p$-gon obstruction, and the ruled-out 125 regular-polygon and 880 saturated-grid affine families. Do NOT repeat those scans!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082_astra/`.
- Push BOTH deep directions:
  1. **Proof (YES — prove $\ge \lfloor n/2 \rfloor$ for all $n$, or break past $n=19$ / prove the sharp $\ge (n-1)/2$ or $\ge n/2 - O(1)$ theorem):** Look at convex-hull peeling, perpendicular-bisector / circle-incidence geometry (since no 3 points are collinear, any circle centered at $p$ intersects any line in $\le 2$ points, and every pair of distinct circles intersects in $\le 2$ points — analyze the exact bipartite point-distance incidence graph, Guth–Katz / Pach–Sharir / Elekes–Sharir / Székely crossing-number / pinned-distance averaging + collinearity-free forbidden subconfigurations!). Note: $n$ points with no 3 collinear have every point seeing at most 2 points on any line — can a clean elementary / crossing-number / bisector-multiplicity argument push the global constant past $1/3$ to $1/2$?!
  2. **Counterexample (NO — explicit algebraic $n \ge 20$ witness with $< \lfloor n/2 \rfloor$ distances and no 3 collinear):** Explore non-regular concentric circles, cyclotomic/algebraic-integer point sets in $\mathbb{Q}(\zeta_m)$, lens/hyperbola/symmetric-pair constructions at $n = 20, 22, 24$ with exact algebraic coordinates (ZERO floating point!).
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1082_astra_receipt.txt` with exact fields `PROBLEM=#1082`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
