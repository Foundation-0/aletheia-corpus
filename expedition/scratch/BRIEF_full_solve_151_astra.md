# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #151 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR an explicit verified finite counterexample graph $G$) of **Erdős Problem #151** (Gallai's conjecture on $\tau(G) \le n - H(n)$ for triangle-free / general graphs — verify the EXACT statement on `erdosproblems.com/151` first!).

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #151 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the full forum thread for #151 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_151_fusion.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_151_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_151/REPORT.md`
The prior run checked all simple undirected circulants through $n=68$ and found a triangle-containing equality witness on $n=41$ vertices, without finding a counterexample or universal proof. Absorb those findings and do NOT redo that circulant scan!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_151_astra/`.
- Carefully analyze BOTH directions:
  - **Counterexample (DISPROVED):** Non-circulant Cayley graphs on non-abelian/product groups, blow-ups, Ramsey-graph / Schläfli / Clebsch / Greenwood–Gleason / Paley / strongly regular / Mycielskian / Borsuk–Kneser / induced-subgraph constructions with small $\alpha(G)$ and large triangle-transversal number $\tau_3(G)$ (remember: verify the exact definition of $\tau(G)$ and $H(n)$ from `erdosproblems.com/151`!). Notice the prior run ALREADY hit equality on $n=41$ vertices — inspect why $n=41$ achieved equality and test whether structured perturbations, blow-ups, or larger Ramsey-like families strictly violate the bound!
  - **Proof (PROVED):** Induction on $n$, independent-set / neighborhood-peeling, Shearer/Ajtai–Komlós–Szemerédi–type or exact finite-induction arguments if the bound is genuinely true.
- If you run any local C++/Python/SAT/ILP search helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless the exact statement of Erdős #151 is completely resolved (e.g., an explicit finite graph $G$ whose exact $\tau(G)$ and $H(n)$ are both certified rigorously with exact-integer/SAT/ILP proofs, OR a complete proof for all $G$).
- For any complete proof or finite counterexample:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_151_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#151`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_151`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_151_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
