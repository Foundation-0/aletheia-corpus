# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #1056 (Astra Ultra)

## Objective
Attempt a **complete full resolution** (unconditional proof OR disproof) of **Erdős Problem #1056** — whether for every integer $k \ge 1$ there exist a prime $p$ and integers $1 \le a_1 < a_2 < \dots < a_{k+1} < p$ such that $\prod_{j=a_i+1}^{a_{i+1}} j \equiv 1 \pmod p$ for all $1 \le i \le k$ (equivalently, $\sup_p \max_{r \in \mathbb{F}_p^\times} \#\{n < p : n! \equiv r \pmod p\} = \infty$).

## Step 0 — Live Openness & Prior-Art Check (Mandatory)
Before investing proof effort, verify that Erdős #1056 is still genuinely open and unclaimed by checking:
1. Local `teorth/erdosproblems` data (`problems.yaml`) and the full forum thread for #1056 on `erdosproblems.com`.
2. Public prior-art repositories: `https://github.com/humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
If a complete public resolution already exists, stop immediately and report `STATUS=ALREADY_SOLVED_IN_PRIOR_ART` with the exact reference.

## Step 1 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, receipt, and report first:
- Prior brief: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/BRIEF_full_solve_1056_qwen.md`
- Prior receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1056_receipt.txt`
- Prior report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1056/PROOF_AND_STATUS.md`
Absorb the exact reduction to factorial fibres $n! \bmod p$ and the prior Lean-verified complex-analytic obstruction. Do NOT spend time brute-forcing $k=17$ naively!

## Step 2 — Full-Closure Mathematical Investigation
Work inside a clean directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1056_astra/`.
- Think conceptually and structurally about BOTH directions:
  - **All-$k$ Construction (YES):** Instead of taking $p$ random and computing $n! \bmod p$, invert the question! Fix a set of integers $a_1 < a_2 < \dots < a_{k+1}$ and ask when $\gcd\big(\prod_{j=a_1+1}^{a_2} j - 1,\; \dots,\; \prod_{j=a_k+1}^{a_{k+1}} j - 1\big)$ has a prime divisor $p > a_{k+1}$! Equivalently, look for structured blocks $B_i = \prod_{j=a_i+1}^{a_{i+1}} j$ whose values $B_i - 1$ share a large prime factor (via algebraic identities, cyclotomic polynomials $\Phi_d(m)$, symmetric/Wilson-type pairings around $p/2$, multiplicative relations among smooth/factorial blocks, or Chebotarev/Dirichlet/pigeonhole constructions forcing a common prime divisor $p > a_{k+1}$!).
  - **Check also $p$-adic / Wilson symmetry & Galois structure:** Notice $n! \cdot (p-1-n)! \equiv (-1)^{n+1} \pmod p$, and investigate whether $k$-fold collisions can be engineered algebraically from polynomial families $P_1(t), \dots, P_k(t)$ with a common irreducible factor $Q(t)$ whose prime divisors exceed the block endpoints!
  - **Check honest difficulty:** If the problem genuinely reduces to an unproved barrier (e.g., Schinzel Hypothesis H or Bateman–Horn or uniform distribution of factorials mod $p$), prove the sharpest possible unconditional theorem AND document the exact obstruction cleanly without overclaiming!
- If you run any local C++/Python helper, wrap it with `timeout -k 5 <seconds>` and ensure ZERO child processes remain running before exit.

## Step 3 — Rigorous Verification Standard
- Never claim `FULL_SOLVE_PROVED` or `FULL_SOLVE_DISPROVED` unless the exact all-$k$ statement of Erdős #1056 is completely and unconditionally resolved.
- For any complete proof or new finite/infinite theorem:
  1. Write a clean self-contained proof document (`REPORT.md`).
  2. Build two independent zero-shared-code exact-integer Python verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` adversarial negative controls, `3/3` R4 parity under `-I -B`, `-I -O -B`, `-I -B -W error`, `PYCACHE=0`).
  3. Formalize in Lean 4 (`lake build` + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only) whenever feasible.

## Step 4 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1056_astra_receipt.txt` with exact key=value lines:
`PROBLEM=#1056`
`PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1056`
`STATUS=<FULL_SOLVE_PROVED|FULL_SOLVE_DISPROVED|PARTIAL_UNSOLVED|ALREADY_SOLVED_IN_PRIOR_ART>`
`CLOSURE_TYPE=<PROOF|COUNTEREXAMPLE|OBSTRUCTION_ONLY|PARTIAL>`
`PRIOR_ART_CHECK=<summary of erdosproblems + humanfia/math check>`
`EXACT_RESULT=<1-2 concise sentences stating exact theorem or wall>`
`WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1056_astra/REPORT.md`
`INDEPENDENT_ORACLE=<PASS|NA>`
`NEGATIVE_CONTROLS=<pass/total>`
`LEAN4_STATUS=<VERIFIED_0_SORRY|PARTIAL|NOT_ATTEMPTED>`
`R4_PARITY=<3/3|NA>`
`CORE_FLOATS=0`
`BARE_ASSERTS=0`
`PYCACHE=0`
`HONEST_CONFIDENCE=<HIGH|MEDIUM|LOW>`
`KNOWN_GAPS_OR_CAVEATS=<honest gaps or NONE>`
