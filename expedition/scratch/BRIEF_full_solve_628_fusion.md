# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #628 (Devin Fusion)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #628** — the Erdős–Lovász Tihany conjecture: for any graph $G$ with $\chi(G) > \omega(G)$ and integers $s, t \ge 2$ with $s + t = \chi(G) + 1$, must $G$ contain two vertex-disjoint induced subgraphs $G_1, G_2$ with $\chi(G_1) \ge s$ and $\chi(G_2) \ge t$?

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#628` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, known proved cases (e.g. $s \le 3$, $\alpha(G) = 2$, line graphs, etc.) on `erdosproblems.com/628` and `teorth/erdosproblems`, and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`.

## Step 1 — Full-Closure Mathematical & Exact-Search Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628/`.
- Focus on the smallest open parameter pair (e.g. $(s, t) = (4, 4)$, $\chi(G) = 7$, $\omega(G) \le 6$, or $(4, 5)$, $\chi(G) = 8$, $\omega(G) \le 7$): search via SAT / ILP / exact C++ / Cayley & circulant graphs, Mycielskian / Kneser / Schrijver / Borsuk / Chvátal / generalized Mycielskian / lex-product & join constructions for an explicit finite counterexample graph $G$ with $\chi(G) > \omega(G)$ that admits NO vertex-disjoint $(s, t)$-chromatic split, OR prove a new general reduction / full closure!
- Remember: for any claimed counterexample $G$, BOTH $\chi(G) = s+t-1$, $\omega(G) < \chi(G)$, AND non-existence of ANY partition $V(G) = A \sqcup B$ with $\chi(G[A]) \ge s$ and $\chi(G[B]) \ge t$ must be certified by exact SAT/branch-and-bound proof or exact independent checker!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization if a full closure is achieved.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_628_receipt.txt`:
`PROBLEM=#628`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
