# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #1082 (Devin Fusion)

## Objective
Attempt a **complete full resolution** of the still-open global conjecture in **Erdős Problem #1082** (global distinct distances with no collinear triple — note the pinned subquestion is settled; focus strictly on the open global conjecture!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#1082` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement of the open global conjecture on `erdosproblems.com/1082` and `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`.

## Step 1 — Full-Closure Mathematical & Exact-Search Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082/`.
- Focus on finding an explicit verified finite planar point configuration (with exact rational / algebraic coordinates!) refuting the open global conjecture (no three points collinear, with strictly fewer than $\lfloor n/2 \rfloor$ distinct distances — verify the exact threshold in `erdosproblems.com/1082`!), OR proving the sharp lower bound for all $n$.
- Leverage exact coordinate algebra (cyclotomic lattices, regular polygon subsets with perturbed radii, circular / concentric-circle algebraic constructions, triangle/square/hexagonal lattice subsets, SAT/CP-SAT/C++ exact searches over exact integer/quadratic-field coordinates — NEVER floating-point approximations!).
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_DISPROVED` without an exact algebraic/rational coordinate witness where non-collinearity (exact nonzero $3\times 3$ determinant for every triple) and exact distinct-distance count are certified with ZERO floating-point error!
- Write `REPORT.md`, two independent zero-shared-code exact verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization if a full resolution is found.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1082_receipt.txt`:
`PROBLEM=#1082`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1082/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
