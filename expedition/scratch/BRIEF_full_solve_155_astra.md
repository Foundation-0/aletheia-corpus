# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #155 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #155**:
Let $F(N)$ be the size of the largest Sidon subset of $\{1,\dots,N\}$. Is it true that for every $k \ge 1$ we have $F(N+k) \le F(N) + 1$ for all sufficiently large $N$? (Or even with $k \approx \varepsilon N^{1/2}$?)

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, dossier, and completed Opus files first:
- Dossier: `#155` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_155/` — specifically read `REPORT.md`, `lean/`, `verify/`, and `explore/`!
Opus already established live openness (`humanfia/math`, `1337isnot1337/solved-conjectures`, `0thernes`, `formal-conjectures`), proved $k \le 2$ in Lean, strictly improved the forum's $g(k)$ table, characterized every $k=3$ local violation, and **proved that the endpoint-window ("local") method cannot reach $k \ge 3$**!
Do NOT waste time redoing the local endpoint-window approach that Opus already proved hits a wall at $k=3$.

## Step 1 — Beyond-Local Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_155_astra/`.
Push strictly **beyond** the endpoint-window local barrier in BOTH directions:
1. **Non-Local Proof / Global Structure (YES for fixed $k \ge 3$, or even $k = o(N^{1/2})$):**
   - Look closely at Opus's exact characterization of $k=3$ violations: in a maximum Sidon set $A \subset \{1,\dots,N+k\}$, shifting or reflecting or taking affine/modular subsets forces global density / Singer-type / Cilleruelo / Lindström / Balogh–Füredi–Roy structure on $A$!
   - Can you prove $F(N+k) \le F(N) + 1$ for $k=3$ (or all fixed $k$) using **global Sidon density / almost-everywhere uniformity / difference-cover rigidity** (e.g., for $A \subset \{1,\dots,N+k\}$ of size $F(N+k) \ge F(N)+2$, both $\{1,\dots,k\}$ and $\{N+1,\dots,N+k\}$ must contain $\ge 2$ elements, AND by translation invariance ANY window of length $N$ contains $\le F(N)$ elements — examine multi-window double counting, Fourier/energy bounds on $A$, or Lindström / Erdős–Turán / Bose–Chowla discrepancy of maximum Sidon sets)?
   - Can you at least prove $F(N+3) \le F(N)+1$ for all sufficiently large $N$, or prove a new unconditional asymptotic/density/average theorem (e.g., density of $N$ where $F(N+k) \ge F(N)+2$, or an exact structural theorem on $k=3$ / $k=4$)?
2. **Counterexample Construction (NO, for some fixed $k \ge 3$):**
   - Remember Singer / Bose–Chowla / Ruzsa Sidon sets have size $q+1$ in $\{1,\dots,q^2+q+1\}$ and $F(N) = \sqrt{N} + O(N^{1/4})$!
   - Could a **Singer / Bose–Chowla / affine-plane Sidon set** (or carefully shifted cyclic Sidon set mod $q^2+q+1$) exhibit infinitely many $N$ where $F(N+k) \ge F(N)+2$ for some fixed $k$? Check exact shifts of cyclic Singer sets $S \subset \mathbb{Z}/(q^2+q+1)\mathbb{Z}$ and Ruzsa sets $R \subset \mathbb{Z}/(p^2-p)\mathbb{Z}$! If a cyclic shift has a cluster of elements near both ends of a cyclic arc of length $N+k$, does $F(N)$ drop by $\ge 2$ or can a different cyclic shift cover $\{1,\dots,N\}$ with $F(N+k)-1$ elements?
   - Test this rigorously! Note the cyclic-shift duality: a Sidon set in $\mathbb{Z}/M\mathbb{Z}$ only gives a counterexample if NO shift (and no other Sidon set) achieves size $F(N+k)-1$ inside $\{1,\dots,N\}$. Analyze what makes $F(N+k)-F(N) \ge 2$ possible or impossible near $N \approx q^2$!
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) for all new proved theorems (building cleanly on Opus's Lean work if helpful).

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_155_astra_receipt.txt` with exact fields `PROBLEM=#155`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_155`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_155_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
