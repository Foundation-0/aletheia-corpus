# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #311 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified counterconstruction) of **Erdős Problem #311** — minimal positive gap $\delta(N) = \min \{ |\sum_{n \in A} 1/n - 1| > 0 : A \subseteq \{1,\dots,N\} \}$ (whether $\delta(N) = e^{-(c+o(1))N}$ or exact exponential rate/lower-upper bounds per `erdosproblems.com/311`).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#311` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, forum thread on `erdosproblems.com/311`, `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/`.
- Notice the exact arithmetic core: $\sum_{n \in A} 1/n - 1 = \frac{M}{L_N}$ where $L_N = \operatorname{lcm}(1, \dots, N) = e^{(1+o(1))N}$, so $\delta(N) \ge 1/L_N = e^{-(1+o(1))N}$ trivially, while Erdős–Graham ask about the sharper decay rate / existence of the constant $c$ or whether $\delta(N) \ge e^{-c N}$ for $c < 1$ (verify the EXACT question on `erdosproblems.com/311`!).
- Investigate prime-power divisibility constraints on $M = L_N(\sum_{n \in A} 1/n - 1)$ (primes $p \in (N/2, N]$ appear once in $\{1,\dots,N\}$, forcing $p \mid M$ whenever $p \notin A$ or forcing exact $p$-adic residue constraints!), lattice-reduction / LLL / pigeonhole / subset-sum constructions near $1$ avoiding primes in $(N/2, N]$, and analytic/combinatorial upper & lower bounds!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and ensure ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write a complete self-contained mathematical report (`REPORT.md`).
- Build two independent zero-shared-code exact-rational/integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
- Formalize key proved theorems (or full proof) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_311_astra_receipt.txt`:
`PROBLEM=#311`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
