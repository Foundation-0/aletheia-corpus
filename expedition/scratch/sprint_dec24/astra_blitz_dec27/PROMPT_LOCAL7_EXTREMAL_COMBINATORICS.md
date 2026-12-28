# Local Codex Astra Blitz #7: Extremal Combinatorics World-Record Hunt — Zarankiewicz $z(m,n;s,t)$, Turán $T(n,k,r)$ & Covering Designs $C(v,k,t)$ (CPU-Only C++ + Standalone `Lean 4.37.1`)

## Mission
Hunt for and formally certify a **GENUINE NEW EXTREMAL COMBINATORICS WORLD RECORD** (strictly tightening a published open gap, proving an exact Zarankiewicz number $z(m,n; s,t)$, improving a Gordon covering design bound $C(v,k,t)$, or improving a Turán / Ramsey / Sidon / packing number) using fast local C++ (`g++ -O3`, max 2 threads), TWO zero-shared-code exact Python oracles (`int`/`Fraction`), and a standalone **`Lean 4.37.1` (`import Init` ONLY)** proof of BOTH a **universal infinite-family bound** AND the **exact witness**!

## Strict Host & Hygiene Rules
- **CPU ONLY, ZERO GPU / ZERO ML TESTING** (`CUDA_VISIBLE_DEVICES=""`).
- Cap threads to **2 threads max** (`OMP_NUM_THREADS=2`, max 2 C++ threads).
- **NO Mathlib `lake build`!** Build ONLY a tiny standalone `Init`-only Lean 4.37.1 project (`<500 MiB` RAM), verified with `lake build --wfail`, `#print axioms` (0 `sorry`, 0 custom axioms), AND `$HOME/.local/bin/leanchecker --fresh` (`RC=0`).
- Work strictly inside `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local7_extremal_combinatorics_record/`.

## Coordination Note (Do NOT Duplicate!)
Another thread already solved $z(10, 61; 3, 6) = 301$ (and its $10\times 25$ / $10\times 61$ $K_{3,6}$-free design family). Target **DISJOINT** open extremal parameters! High-leverage disjoint targets:
1. **Open Zarankiewicz numbers $z(m, n; s, t)$** for $(s,t) \in \{(3,3), (3,4), (3,5), (4,4)\}$ (check published tables by Damásdi–Héger–Szőnyi, Collins–Riasanovsky–Wallace–Radziszowski, Tan, Roman, Čulík, Guy! Specifically open cases where $z(m,n;s,t)$ has a 1-to-3 gap between best construction and Roman/double-counting/ILP upper bound — e.g. $z(m,n;3,3)$ for $m \ge 15$ or $z(m,n;3,4)$, $z(m,n;4,4)$ for $m,n \in [13, 30]$!).
2. **Gordon's Covering Design tables $C(v, k, t)$** (La Jolla Covering Repository) OR **Turán numbers $T(n, k, r)$** (de Caen / Sidorenko / Keevash / Markström) where cyclic/group-orbit/simulated-annealing C++ search can strictly beat a published upper bound (smaller covering!) OR an exact rational LP / double-counting theorem improves a lower bound!
3. **Bipartite / Hypergraph Ramsey & Sidon / $B_h$-set extremal records** ($B_2[g]$ / $B_3$ / $B_4$ modular Sidon sets, Golomb rulers, or small multicolor Ramsey numbers!).

## Step 1: Fast Target Screening & Prior-Art Check
Screen 3–5 concrete open gaps (checking exact known bounds cleanly so ZERO rediscovery of known numbers!). Pick the sharpest target where you can prove **BOTH**:
- a **new exact record construction OR exact value determination** (verified by TWO zero-shared-code exact oracles + exact exhaustion/ILP/double-counting upper bound!), AND
- a **general universal theorem** (infinite-family double-counting / convex Jensen / Roman-type / incidence inequality proved for ALL parameters in `Lean 4.37.1` `import Init`!).

## Step 2: Fast C++ (`g++ -O3`, max 2 threads) + Dual Exact Python Oracles
- Implement fast bit-packed C++ search (`uint64_t` bitmasks + `popcount` + simulated annealing / tabu / exact backtracking / branch-and-bound).
- Independently verify EVERY claim (matrix dimensions, number of ones, forbidden submatrix absence across ALL $\binom{m}{s}\binom{n}{t}$ or exact triple-count histogram, covering completeness across ALL $\binom{v}{t}$ $t$-subsets, AND upper-bound infeasibility!) with TWO zero-shared-code exact Python oracles (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s, 0 floats!).

## Step 3: Standalone `Lean 4.37.1` (`import Init`) Formal Proof + `leanchecker --fresh`
Build a clean standalone `Init`-only Lean 4.37.1 package inside `local7_extremal_combinatorics_record/deliverable/lean/` proving the universal upper/lower bound theorem + exact concrete certificate (`lake build --wfail`, `#print axioms`, `$HOME/.local/bin/leanchecker --fresh` `RC=0`!).

## Step 4: PR-Ready Deliverable & Receipt
Stage `deliverable/` (`README.md`, `FINDINGS.md`, `REPORT.md`, `SHA256SUMS` 100% OK, C++ + dual Python oracles, Lean proofs, `apros --dupes --strict` `0/0` on all markdown docs!) and write a crisp receipt at:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local7_extremal_combinatorics_record/ASTRA_LOCAL7_RECEIPT.md`.
