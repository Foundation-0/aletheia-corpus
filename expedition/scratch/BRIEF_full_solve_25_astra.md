# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #25 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified counterconstruction) of **Erdős Problem #25** — logarithmic density of one-residue delayed sieves.

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#25` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact mathematical statement, all forum posts on `erdosproblems.com/25`, `teorth/erdosproblems` (`problems.yaml`), and confirm no full resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`. If already solved in prior art, stop and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART`.

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_25_astra/`.
- Carefully investigate BOTH directions:
  - **Counterconstruction (NO):** Can one construct an explicit delayed sieve sequence $(n_i, a_i)$ with one residue class removed per $n_i$ (satisfying the exact hypotheses of #25) such that the remaining set $A$ has **no logarithmic density** (i.e. $\underline{\delta}(A) < \overline{\delta}(A)$), via block-oscillating / scale-separated / Erdős–Besicovitch / Behrend-type density swings where alternating logarithmic windows are heavily sieved vs barely sieved?
  - **Proof (YES):** Or does every valid one-residue delayed sieve force convergence of $\frac{1}{\log x} \sum_{m \le x,\, m \in A} \frac{1}{m}$ via Davenport–Erdős / Besicovitch / multiplicative-measure / martingale convergence?
- If you run any C++/Python helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 2 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless every hypothesis and limiting estimate is completely proved with zero unproved gaps.
- Write a complete self-contained mathematical report (`REPORT.md`).
- Build two independent zero-shared-code exact-rational/integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
- Formalize the complete proof (or key structural lemmas) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_25_astra_receipt.txt`:
`PROBLEM=#25`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_25_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
