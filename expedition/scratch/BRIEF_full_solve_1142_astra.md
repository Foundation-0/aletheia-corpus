# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #1142 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1142** — whether there are infinitely many (or any beyond 105) integers $n$ such that $n - 2^k$ is prime for every $1 \le 2^k < n$ (verify exact statement on `erdosproblems.com/1142`!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#1142` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, forum posts on `erdosproblems.com/1142`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`. If already solved, report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1142_astra/`.
- Notice the sharp covering-system / multiplicative-order lever: if $n \equiv 2^k \pmod p$ for some prime $p$ and some $k$ with $2^k < n$, then $p \mid (n - 2^k)$, forcing $n - 2^k = p$! Check whether an explicit finite covering system of multiplicative orders $\operatorname{ord}_p(2)$ (using Fermat/Mersenne/Zsigmondy primes) covers ALL residue classes of $n$ (proving finiteness completely, or proving all $n > 105$ fail!), OR isolate the exact Vaughan/Hough/covering-system wall and prove the sharpest unconditional bound!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1142_astra_receipt.txt` with exact fields `PROBLEM=#1142`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1142_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
