# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #628 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified finite counterexample) of **Erdős Problem #628** — the Erdős–Lovász Tihany conjecture: if $\chi(G) > \omega(G)$ and $s, t \ge 2$ satisfy $s + t = \chi(G) + 1$, must $G$ contain vertex-disjoint induced subgraphs $G_1, G_2$ with $\chi(G_1) \ge s$ and $\chi(G_2) \ge t$?

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_628_fusion.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_628_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628/REPORT.md`
Absorb the all-pair Schrijver/Kneser proof, the even-order Cayley $\chi=7$ $(4,4)$-split proof, and the odd circulant search through order 43. Do NOT repeat those!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628_astra/`.
- Push BOTH deep directions:
  1. **New Structural Theorem / Full Proof (YES):** Analyze the critical case $(s, t) = (4, 4)$, $\chi(G) = 7, \omega(G) \le 6$ (or general $(s,t)$ with bounded stability number $\alpha(G) = 3$, quasi-line graphs, claw-free / $P_5$-free / $2K_2$-free / small-$\omega$ / vertex-critical 7-chromatic graphs via Stiebitz–Mozhan–Kierstead–Kostochka / Gallai tree / Kempe-chain / independent-set peeling / Lovász local / critical-graph structure!). Can we close **$(s,t) = (4,4)$** completely, OR close $\alpha(G) = 3$ (the classic next frontier after Balogh–Kostochka–Prince–Stiebitz $\alpha(G) = 2$!)?!
  2. **Counterexample (NO):** Search non-circulant odd-order vertex-transitive / Paley-like / generalized Mycielskian / Borsuk / Schläfli / graph-product / SAT-guided small 7-chromatic graphs with $\omega \le 6$ for a genuine non-splitting witness!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_628_astra_receipt.txt` with exact fields `PROBLEM=#628`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_628_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
