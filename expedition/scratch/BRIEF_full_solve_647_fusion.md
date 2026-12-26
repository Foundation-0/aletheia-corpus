# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #647 (Devin Fusion)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #647** — whether there exists an integer $n > 24$ such that $\max_{m < n}(m + \tau(m)) \le n + 2$ (a second divisor-function barrier after $n = 24$; verify exact statement on `erdosproblems.com/647`!).

## Step 0 — Read Dossier & Verify Exact Statement (Mandatory)
1. Read the `#647` target dossier in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (and `WAVE2_FULL_SOLVE_TARGETS.json`).
2. Verify the exact statement, known search bounds (check forum posts on `erdosproblems.com/647` so you don't redo ranges already exhausted!), and confirm no complete resolution appeared in `humanfia/math`, `1337isnot1337/solved-conjectures`, or `0thernes`.

## Step 1 — Full-Closure Mathematical & High-Speed Exact Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647/`.
- Note: a barrier $n > 24$ requires EVERY $k \ge 1$ to satisfy $\tau(n - k) \le k + 2$! That gives ultra-strong modular sieving constraints on $n$:
  - $n - 1$ must have $\tau(n-1) \le 3$ (so $n-1 = p$ or $p^2$!)
  - $n - 2$ must have $\tau(n-2) \le 4$ (prime, $p^2$, $p^3$, or $pq$)
  - $n - 3$ must have $\tau(n-3) \le 5$, $n - 4$ must have $\tau(n-4) \le 6$, etc.
  - Because one of $n-1, n-2$ is even, and multiples of $6, 12, 24, 30, 60, \dots$ have huge $\tau$, CRT + segmented bit-sieve eliminates $>99.999\%$ of residues instantaneously!
- Push BOTH:
  1. **Targeted modular/CRT high-speed search** (strictly bounded with `timeout -k 5 <seconds>`, ZERO surviving child processes!) well past known search frontiers looking for an explicit witness $n > 24$!
  2. **Structural / covering-system / sieve analysis** checking whether modular obstructions force a contradiction for large $n$ or prove a sharp new lower bound / conditional theorem!

## Step 2 — Rigorous Verification Standard
- For any explicit witness $n > 24$: certify $\tau(n-k) \le k+2$ for ALL $1 \le k \le n-1$ (note for $k \ge \tau_{\max}(n) - 2$, e.g. $k \ge 2\sqrt{n}$ or sharp Ramanujan/Nicolas $\tau(m)$ bound, it holds automatically; verify EVERY $k$ up to a rigorously proved upper threshold with exact integer factorization!).
- Write `REPORT.md`, two independent zero-shared-code exact-integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization if a witness or full proof is found.

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_647_receipt.txt`:
`PROBLEM=#647`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary>`
`EXACT_RESULT=<1-2 concise sentences>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_647/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
