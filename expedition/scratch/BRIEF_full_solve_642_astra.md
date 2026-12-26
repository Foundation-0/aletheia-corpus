# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #642 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified counterexample) of **Erdős Problem #642** (cycles with more diagonals than vertices — verify exact statement on `erdosproblems.com/642` first!).

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #642 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the full forum thread for #642 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief and partial findings first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_642_opus.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_642/`
The prior run hit its 30-minute cap after working inside `full_solve_642/`. Inspect every file, script, lemma, and Lean file already produced there so you build directly on top of it rather than repeating it!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_642_astra/`.
- Investigate BOTH directions deeply:
  - **Upper bound $f(n) = O(n)$ (YES):** Structural graph theory (2-connected block decomposition, ear decompositions, outerplanar / Halin / chord-density bounds, Chen–Erdős–Staton, Draganić–Methuku–Munhá Correia–Sudakov, minimal counterexample / discharging / DFS-tree chord counting, average-degree induction, spectral or separator arguments).
  - **Superlinear construction $f(n) / n \to \infty$ (NO):** Explicit infinite family of $n$-vertex graphs with $\omega(n)$ edges where every cycle has at most $|C|$ chords (e.g., high-girth / Ramanujan / incidence / polarity / algebraic / iterated blow-up or subdivision constructions where long cycles are chord-sparse!).
- If you run any local C++/Python helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless the exact statement of Erdős #642 is completely resolved with zero gaps.
- For any complete proof, explicit construction, or strong new partial theorem:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-integer/rational Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize key theorems (or full proof) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_642_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#642`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_642`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_642_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
