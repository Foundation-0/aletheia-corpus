ALETHEIA-SCOPE: pure-math

# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #1210 (Opus High)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1210** — uniform reciprocal weight bound for pairwise-coprime sets (verify exact statement on `erdosproblems.com/1210`!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#1210` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, forum posts on `erdosproblems.com/1210`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`. If already solved, report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210/`.
- Exploit exact weighted packing LP duality (each pairwise-coprime element consumes disjoint prime factors $p \mid a$!), exact prime-power weight allocations, dual certificates over primes, or explicit counterconstructions if the uniform bound fails!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-rational verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1210_receipt.txt` with exact fields `PROBLEM=#1210`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1210/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
