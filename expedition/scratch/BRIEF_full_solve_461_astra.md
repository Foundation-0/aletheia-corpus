# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #461 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof or explicit verified counterexample) of **Erdős Problem #461** — the minimum number $F(t)$ of distinct $t$-smooth parts $s_t(m)$ appearing across integers $m \in [n+1, n+t]$ (as $n$ varies), specifically whether $F(t) \gg t$.

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #461 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the forum thread for #461 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief and partial findings first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_461_opus.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_461/`
The prior session timed out at 30 minutes after computing exact $F(t)$ values up to $t \approx 56$ and partial Lean lemmas. Absorb those tables and lemmas directly, and focus your effort on closing the asymptotic/universal question!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_461_astra/`.
- Analyze why distinct $t$-smooth components $s_t(m)$ can collide across $[n+1, n+t]$: two integers $m_1 < m_2$ in $[n+1, n+t]$ share $s_t(m_1) = s_t(m_2) = s$ iff $m_1 = s u_1, m_2 = s u_2$ where $u_1, u_2$ are $t$-rough (all prime factors $> t$), so $m_2 - m_1 = s(u_2 - u_1) < t$, forcing $s < t / (u_2 - u_1)$ and severely constraining both $s$ and the $t$-rough gap!
- Check whether counting $t$-rough multiples, Selberg/sieve bounds, prime-power pigeonhole arguments, Chinese Remainder Theorem constructions (for a sublinear counterexample $F(t) = o(t)$), or Erdős–Selfridge / Sylvester–Schur / smooth-rough decomposition arguments close $F(t) \gg t$ (YES) or construct $n(t)$ with $F(t) = o(t)$ (NO).
- If you run any local C++/Python helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless the full asymptotic / universal statement of Erdős #461 is completely resolved with zero unproved gaps.
- For any complete proof or disproof:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-integer/rational Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize the complete proof (or main self-contained theorems) in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_461_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#461`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_461`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_461_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
