# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #850 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #850** — whether there exist distinct positive integers $x \ne y$ such that $x, y$ have the same prime factors, $x+1, y+1$ have the same prime factors, and $x+2, y+2$ have the same prime factors (Erdős–Woods triple of length 3; verify exact statement on `erdosproblems.com/850`!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#850` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, forum posts on `erdosproblems.com/850`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`. If already solved, report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_850_astra/`.
- Recall the classic pair $x=2, y=8$ ($2$ and $8$ share prime support $\{2\}$, $3$ and $9$ share $\{3\}$) and $x=75, y=1215$! Look for algebraic polynomial identities (Pell / $S$-unit / cyclotomic / rational-curve / algebraic-identity constructions producing an explicit pair $(x, y)$ where $\operatorname{rad}(x)=\operatorname{rad}(y)$, $\operatorname{rad}(x+1)=\operatorname{rad}(y+1)$, and $\operatorname{rad}(x+2)=\operatorname{rad}(y+2)$!), OR prove sharp unconditional obstructions / $S$-unit / Baker / abc-free modular restrictions on any solution!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_850_astra_receipt.txt` with exact fields `PROBLEM=#850`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_850_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
