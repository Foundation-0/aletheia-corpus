# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #243 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified counterexample sequence) of **Erdős Problem #243** — rationality of $\sum_{n=1}^\infty 1/a_n$ for rapidly growing integer sequences near the Sylvester recurrence ($a_{n+1} \sim a_n^2$, exact hypotheses per `erdosproblems.com/243`).

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #243 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the full forum thread for #243 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_243_opus.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_243_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_243/PROOF_AND_STATUS.md`
Absorb the exact forced-tail dynamics ($\Delta_n = p_n - e_n$, $e_n$ centred residue of $q_n \bmod p_n$), W. Cook's Theorem A (bounded rise implies Sylvester), the prior Lean-verified Lemma 3 blocking sustained $+1$ rises, and the exhaustive check of starting fractions $d \le 3000$. Do NOT re-prove those — focus directly on whether unbounded/arbitrarily large numerator-rise dynamics can persist infinitely often under the exact growth hypotheses (NO: counterexample construction) OR must terminate in finite time (YES: global descent / potential function / Padé / Diophantine / $p$-adic / continued-fraction obstruction)!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_243_astra/`.
- Test BOTH directions sharply:
  - **Disproof (explicit rational sum with non-Sylvester tail):** Can one construct an explicit rational number $p_0/q_0$ and sequence $(a_n)$ satisfying $\lim a_n/a_{n-1}^2 = 1$ (check exact hypothesis!) where $p_n \to \infty$ (unbounded numerator) by carefully engineering sparse, exponentially accelerating positive jumps $e_n < 0$ while keeping $\Delta_n = o(a_n^2)$? Look closely at the recurrence $(p_{n+1}, q_{n+1}) = (\dots)$ backwards or via telescoping rational series!
  - **Proof (every such rational sum is eventually Sylvester):** Look for a global Lyapunov / height / modular-valuation / Roth-style / Liouville-style obstruction ruling out $p_n \to \infty$ under the exact asymptotic hypothesis.
- If you run any local C++/Python helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless the exact statement of Erdős #243 is completely resolved with zero unproved gaps.
- For any complete proof or counterexample:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-rational Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_243_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#243`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_243`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_243_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
