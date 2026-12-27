# Frontier Pure Mathematics Research Strike: Erdős Problem 934 ($h_t(d)$, Maximum Edges with Bounded Edge-Distance)

## Problem Definition (Verbatim from `FormalConjectures/ErdosProblems/934.lean`)
For a finite simple graph $G = (V, E)$, say $G$ has two edges at distance at least $t$ (`HasFarEdges G t`) if there exist edges $uv, wx \in E$ such that every vertex $a \in \{u, v\}$ and every vertex $b \in \{w, x\}$ satisfy $\operatorname{dist}_G(a, b) \ge t$ (with $\operatorname{dist} = \infty$ in different components). Equivalently, $G$ has NO two edges at distance $\ge t$ iff for every pair of edges $e_1 = uv$ and $e_2 = wx$,
$$\min_{a \in \{u, v\},\; b \in \{w, x\}} \operatorname{dist}_G(a, b) \le t - 1.$$
(Equivalently, the line graph $L(G)$ has diameter at most $t$, where adjacent edges have line-graph distance $1$, edges linked by a single bridge edge have vertex-pair min distance $1$ and line-graph distance $2$, and `¬ HasFarEdges G 3` means every pair of edges has some endpoint pair at graph distance $\le 2$, i.e., $L(G)$ has diameter $\le 3$!)

Define $h_t(d)$ as the least integer $m$ such that every finite simple graph $G$ with maximum degree $\Delta(G) \le d$ and $|E(G)| \ge m$ satisfies `HasFarEdges G t`. Equivalently,
$$h_t(d) - 1 = \max\Bigl\{|E(G)| : \Delta(G) \le d \text{ and } \forall uv, wx \in E(G),\; \min_{a \in \{u,v\},\, b \in \{w,x\}} \operatorname{dist}_G(a, b) \le t - 1\Bigr\}.$$

## Known Frontier (December 2026)
- $t = 1$: $h_1(d) = d + 1$ ($d \ne 2$), $h_1(2) = 4$. (Solved)
- $t = 2$: $4 h_2(d) \le 5 d^2 + 4$, equality for even $d$ (CGTT90). (Solved)
- $t = 3$, small $d$:
  - $h_3(3) = 23$ (CCJK22, exact: max edges $= 22$).
  - $h_3(4) \ge 71$ (KMP26, max edges $\ge 70$; trivial upper bound from $2 h_3(d) \le 3 d^3 + 2$ gives $h_3(4) \le 97$).
- $t = 3$, asymptotic:
  - Lower bound: $\liminf_{d \to \infty} \frac{h_3(d)}{d^3} \ge \frac{253}{225} = 1.124444\dots$ (KMP26, Theorem 1.11, refuting CCJK22's conjecture $h_3(d) \le d^3 - d^2 + d + 2$).
  - Upper bound: $h_t(d) \le \frac{3}{2} d^t + 1$ for all $t \ge 1$ (CCJK22, Theorem 6), so $\limsup_{d \to \infty} \frac{h_3(d)}{d^3} \le \frac{3}{2} = 1.5$.
- $t \ge 4$, asymptotic:
  - Lower bound: $\liminf_{d \to \infty} \frac{h_t(d)}{d^t} \ge 1$ for all $t \ge 2$ (Cames van Batenburg & Korsky, Aug 2026).
  - Upper bound: $\limsup_{d \to \infty} \frac{h_t(d)}{d^t} \le \frac{3}{2}$ for all $t \ge 1$.

## Mission: Push the Genuine Open Frontier on One or More of Targets A–D
Attack ALL FOUR open frontiers systematically using exact mathematics + fast Python/C++ search (`~/.venvs/aletheia-gpu/bin/python`, `g++ -O3`) and aim for **at least one genuinely new proved record** (with exact rational arithmetic, zero gaps, and independent verification):

1. **Target A (Asymptotic Lower Bound for $t = 3$):** Can we **strictly beat $\frac{253}{225} = 1.124444\dots$** for $\liminf_{d \to \infty} h_3(d)/d^3$ (or even $\limsup$ first, then lift to $\liminf$ via divisibility/rounding)?
   - Notice $225 = 15^2$! Investigate BOTH how $\frac{253}{225}$ arises (weighted blow-ups of diameter-2 / Moore-like / incidence / $C_5$ / Petersen / projective-plane / subdivision / star-augmented base graphs where `¬ HasFarEdges G 3` holds!) AND how to strictly beat it:
     - Asymmetric weighted blow-ups of projective-plane incidence graphs ($PG(2, q)$), generalized quadrangles, polarity graphs (Erdős–Rényi brown graphs $ER_q$), Hoffman–Singleton / Higman–Sims / cages / $C_5$-expansions with pending cliques/stars/bipartite attachments, and exact quadratic/cubic programming over blow-up profiles!
     - **CRITICAL:** Carefully check the exact condition `¬ HasFarEdges G 3`: every pair of edges $(uv, wx)$ must have some endpoint pair $(a, b) \in \{u,v\}\times\{w,x\}$ with $\operatorname{dist}_G(a, b) \le 2$! Be 100% rigorous about internal edges inside blown-up parts AND pendant/star edges AND bipartite cross-edges!
     - If you find a family beating $253/225$, prove BOTH the asymptotic constant $c > 253/225$ (exact `fractions.Fraction`) AND construct explicit finite realizations for several $d$ verified by exact all-pairs shortest-path / BFS check!
2. **Target B (Asymptotic Lower Bound for $t = 4$, and general $t \ge 4$):** Can we **strictly beat $1$** for $\liminf_{d \to \infty} h_4(d)/d^4$ (or $\limsup_{d \to \infty} h_4(d)/d^4 > 1$, or general $t \ge 4$)?
   - Think: why did $t=2$ give $5/4 = 1.25$ ($C_5$ blow-up!), and $t=3$ beat $1$ (`253/225 > 1`) via diameter-2 / Moore-type + blow-up trick? Can we attach a $C_5$ blow-up or star-cliques or projective-plane / generalized-polygon / Moore-tree construction to push $h_4(d)/d^4$ strictly above $1$ (e.g., $\frac{5}{4}$? or $1 + c$ for an exact rational $c > 0$)?!
   - Even proving $\liminf_{d \to \infty} h_t(d)/d^t > 1$ for $t = 4$ (or ALL $t \ge 2$!) would be an immediate **major breakthrough** beating the Aug/Dec 2026 record!
3. **Target C (Tighter Lower Bound on $h_3(4)$ — or $h_3(5), h_4(3)$):**
   - For $h_3(4)$: current record is $h_3(4) \ge 71$ (max edges $\ge 70$). Use fast C++ simulated annealing / tabu search / algebraic lifting (e.g. from $PG(2,2)$ Fano, Petersen, Heawood, $K_{3,3}$, $C_5$ products, degree-4 graphs on $36\dots 50$ vertices) to search for a max-degree-4 graph with **$\ge 71$ edges** and `¬ HasFarEdges G 3`! Any explicit verified graph with $m \ge 71$ edges proves $h_3(4) \ge m + 1 \ge 72$ unconditionally!
   - Also check $h_4(3)$ (unknown or sparse record?) and $h_3(5)$.
4. **Target D (Strict Improvement on the Upper Bound $\frac{3}{2} d^t + 1$ for $t = 3$ or general $t$):**
   - Inspect why CCJK22 gives $h_t(d) \le \frac{3}{2} d^t + 1$ (hint: take an edge $uv$ of max or min degree / 2-ball neighborhood counting: vertices at distance $\le t-1$ from $\{u, v\}$ number at most $2(1 + (d-1) + \dots + (d-1)^{t-1})$, wait — if every edge must intersect the $(t-1)$-ball of $uv$ AND of every other edge, double-counting edges in $N_{\le t-1}(u) \cup N_{\le t-1}(v)$ gives $\approx d^t$? No, wait: for $t=2$, $N_{\le 1}(u) \cup N_{\le 1}(v)$ has $\le 2d$ vertices -> $\le d^2$? Why is $h_2(d) = \frac{5}{4} d^2 + 1$? Because edges can have BOTH endpoints outside $N_{\le 0}(u,v)$ as long as ONE endpoint is in $N_1(u) \cup N_1(v)$! So an edge at distance $t-1$ from $\{u,v\}$ has ONE endpoint in $N_{t-1}(\{u,v\})$ and its OTHER endpoint in $N_t(\{u,v\})$!).
   - Analyze carefully whether exact discharging / neighborhood overlap / Cauchy-Schwarz / LP on the distance layers from a minimum-degree or extremal edge strictly beats $3/2$ for $t = 3$ (e.g., $h_3(d) \le (c + o(1)) d^3$ with $c < 3/2$)!

## Verification, Honesty & Deliverables
1. **ZERO handwaving, ZERO numerical-only claims:**
   - Every construction MUST be verified by a **zero-shared-code exact integer/rational oracle** (`verify_erdos934.py`) checking:
     - Simple graph (no self-loops, no parallel edges),
     - Exact max degree $\Delta(G) \le d$,
     - Exact all-pairs edge-distance check: $\forall e_1, e_2 \in E(G),\; \min_{a \in e_1, b \in e_2} \operatorname{dist}_G(a, b) \le t - 1$,
     - Exact edge count $|E(G)|$,
     - For asymptotic theorems: BOTH exact algebraic proof (verified symbolically with `sympy` / `fractions.Fraction`) AND finite realizations for concrete $d$ (including non-divisible $d$ if claiming $\liminf$, NOT just $\limsup$ along a subsequence!).
   - Include at least 5 **negative controls** (e.g., graphs that violate $\Delta \le d$ by 1, or have one pair of edges at distance $t$, confirming the verifier rejects them).
   - Check `3x R4` determinism (`~/.venvs/aletheia-gpu/bin/python -I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s, identical stdout SHA-256).
   - Do **NOT** run `lake build` (machine GPU is busy). You MAY include a clean, self-contained Lean 4 theorem & proof sketch (`Erdos934Record.lean`, explicitly tagged `uncompiled_source`) matching `FormalConjectures/ErdosProblems/934.lean` definitions!
2. **Files to write in the working directory:**
   - `verify_erdos934.py` (exact self-contained verifier, `3x R4` clean)
   - `ERDOS934_FRONTIER_PROOFS.md` (complete proofs, exact formulas, constructions, upper-bound analysis, honest scope/novelty accounting — clearly distinguishing $\liminf$ vs $\limsup$ and finite vs asymptotic)
   - `FINDINGS.md` (`<= 30` lines: verbatim headline numbers/bounds, exact formulas, falsifier/negative controls, `3x R4` stdout SHA-256, file inventory)
   - `r4_normal.out`, `r4_optimized.out`, `r4_warnings.out`
   - `SHA256SUMS` covering all deliverables (verified via `sha256sum -c SHA256SUMS`).

Budget ~16 minutes carefully: spend the first ~8 minutes discovering & proving the strongest genuine record(s) across Targets A, B, C, D (prioritize **beating `253/225` for $t=3$** and **beating `1` for $t \ge 4$** and **beating `71` for $h_3(4)$** and **beating `3/2` upper bound**!), then spend the last ~8 minutes locking down airtight proofs, exact verifiers, `3x R4`, and `SHA256SUMS`.
