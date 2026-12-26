# SOP-27 Why-Peel, Neighbor Excavation & Record Push: Erdős Problem #311 (Astra Ultra)

## Objective
Perform a deep **SOP-27 Retrodictive Why-Peel + SOP-22 Neighbor Excavation + Record Push** on our verified record in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/` for **Erdős Problem #311** ($\delta(N) = \min\{|1 - \sum_{n\in A} 1/n| \ne 0 : A \subseteq \{1,\dots,N\}\}$).

## Step 0 — Read Completed #311 Record Completely
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_311_astra/REPORT.md` and inspect its exact scripts, certificate records, and 23 Lean 4 theorems (`0 sorry`, `leanchecker --fresh` RC=0) proving:
1. $\liminf_{N\to\infty} \frac{-\log \delta(N)}{N} < 0.81272439812448$ via a degree-376 product on 15 records (improving Dec 2026 `isitsolved.com/journal/2612.01445`),
2. $-\log \delta(N) \ge (1 - o(1)) N / b(N)$, where $b(N)$ is the first height with at least $N$ distinct reciprocal subset sums.

## Step 1 — Push the Record Further + Peel the Mechanism
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/`.
1. **Can the Exponent Be Pushed Strictly Lower?**
   - Why did the 15-record / degree-376 product land at `0.81272439812448`?
   - Peel the exact multiplicative/combinatorial bottleneck: is the exponent limited by (a) finite search depth on record denominators/blocks, (b) degree / block-scaling geometry, (c) prime-density / LCM-growth asymptotics ($\log \mathrm{lcm}(1,\dots,N) \sim N$), or (d) an intrinsic barrier of the product-of-records architecture?
   - Search systematically with exact-integer/rational optimization (with `timeout -k 5 <seconds>` on every helper!) for a strictly better valid finite product/record configuration (pushing strictly below `0.81272439812448` — e.g., `< 0.80` or `< 0.78` or as low as exact arithmetic and Lean 4 can certify!).
   - Also check whether **non-product** constructions (e.g., adaptive Egyptian-fraction / greedy-with-slack / Chinese-remainder-tuned subset sums or inhomogeneous block combinations) break the product-template barrier completely!
2. **SOP-27 Recursive Why-Peel (Concrete Layers Until Bedrock — Zero Metaphysics):**
   - Strip labels to bare operators: Egyptian subset-sum approximation to $1$ = sparse $\{0,1\}$-linear combinations of $1/n$ vs $\mathrm{lcm}(1,\dots,N)$ grid spacing ($\delta(N) \ge 1/\mathrm{lcm}(1,\dots,N) = e^{-(1+o(1))N}$).
   - Stand in the solved future where the true constant $c_* = \liminf (-\log\delta(N))/N$ (or $c_* = 0$ vs $c_* \in (0,1]$) is known: what hidden assumption in the current 15-record product and in the $N/b(N)$ converse is blocking a sharp bound?
   - Peel layer by layer until buildable yield reaches zero or arithmetic bedrock.
3. **SOP-22 Neighbor Excavation (`U-1..U-5`):**
   - Check adjacent Erdős unit-fraction problems (e.g., #310, #312, #313, #314, #321, or exact reciprocal subset-sum growth $b(N)$): does the exact-operator mechanism (degree-$D$ record product + $N/b(N)$ converse) immediately yield a sharp new theorem or record on a neighbor?

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer/rational verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) for ANY improved record constant or new structural theorem!

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/peel_311_astra_receipt.txt` with exact fields `PROBLEM=#311_PEEL`, `BASELINE_RECORD=0.81272439812448`, `NEW_RECORD_OR_SAME`, `IMPROVEMENT_VERIFIED`, `WHY_PEEL_LAYERS`, `NEIGHBOR_UNLOCKS`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/peel_311_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
