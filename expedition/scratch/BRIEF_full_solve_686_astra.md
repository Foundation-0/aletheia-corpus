# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #686 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof or explicit verified counterexample) of **Erdős Problem #686** — whether every integer $N \ge 2$ can be written as a ratio of two disjoint equal-length products of consecutive positive integers.

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #686 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the forum thread for #686 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief and partial findings first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_686_opus.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_686/`
The prior session timed out at 30 minutes after proving a Pell construction for all non-square integers $N$ and deciding the $k=2$ case for squares. Absorb those lemmas and focus your effort directly on the remaining open obstruction: **perfect squares $N = m^2$ (and higher powers / $k \ge 3$ parametric families or an impossibility obstruction)**!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_686_astra/`.
- Explore whether parametric algebraic identities (polynomial identities in consecutive products, Pell/norm-form equations, elliptic/genus-1 rational points, Thue/factorization cascades, or recursive telescoping identities for $k \ge 3$) represent ALL integers $N \ge 2$, including all squares $N = m^2$, OR whether a specific small square (e.g. $N=4, 9, \dots$) admits an arithmetic/valuation/size obstruction.
- Cross-pollinate with exact integer factorization, lattice/Pell structure, and prime-valuation analysis.
- If you run any compiled C++/Python search helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless every case (including all squares and edge cases) is completely and unconditionally resolved.
- For any complete proof or counterexample:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize the complete proof (or key universal reduction theorems) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_686_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#686`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_686`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_686_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
