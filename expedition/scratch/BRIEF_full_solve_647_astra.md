# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #647 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR explicit verified witness $n > 24$) of **Erdős Problem #647** — whether there exists $n > 24$ with $\max_{m < n}(m + \tau(m)) \le n + 2$.

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_647_fusion.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_647_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647/REPORT.md`
The prior run already excluded $(10^{22}, 10^{22}+10^{15}]$ and a $10^{15}$-wide window above $10^{30}$ (extending the reported $10^{22}$ GPU frontier) and proved that for every fixed divisor cutoff $B$, arbitrarily large $n$ pass the $B$-bounded divisor test. Do NOT repeat those searches!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647_astra/`.
- Focus on BOTH deep directions:
  1. **Impossibility / Obstruction (NO — prove $n \le 24$ or $n \le N_0$):** Can a growing/adaptive divisor-sum / Vaughan / smooth-number / Erdős–Selfridge / Selberg-sieve / prime-gap / parity+small-prime covering argument bypass the fixed-$B$ sieve barrier proved above and force a contradiction for large $n$? Or prove sharp unconditional upper bounds on the counting function of barriers up to $X$, or prove non-existence for whole arithmetic/structured families!
  2. **Explicit Witness (YES — find $n > 24$):** Notice the fixed-$B$ sieve leaves infinitely many survivors — investigate whether a carefully chosen CRT residue class (avoiding ALL small smooth numbers at small offsets $k$, e.g. $n \equiv 2$ or $8 \pmod{12}$ etc. where every near-by $n-k$ has minimal prime power divisors) combined with targeted Baillie-PSW/exact factorization search finds a barrier $n > 24$!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) where feasible.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_647_astra_receipt.txt` with exact fields `PROBLEM=#647`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
