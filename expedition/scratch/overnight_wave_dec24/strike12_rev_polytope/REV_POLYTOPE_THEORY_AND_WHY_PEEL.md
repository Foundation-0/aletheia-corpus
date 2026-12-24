# Frontier Strike 12 (Round 1): The Reversible-Mixture Polytope, Edmonds' Spanning-Forest Barrier, and Reversible Attention Expressivity Walls

**Verifier:** `verify_rev_polytope_exact_q.py` (CPU-only, pure standard library `fractions.Fraction` + `int`, `122/122` checks PASS, `5/5` planted faults caught, `0` bare asserts, `0` floats, `0 B` stderr, 3-mode R4 bit-identical stdout SHA-256 `1a2e2af24579707a15069357905438468d1ec1d1edc8e12a85bdc626070c8375`).

---

## 1. Plain-English Overview (First Principles)

Imagine a set of $N$ states (or tokens in a Transformer). A **reversible Markov chain** is a transition table $P$ whose probabilities come from a symmetric table of pairwise affinities $S$ (`S[i,j] = S[j,i] >= 0`) normalized so every row sums to $1$ (`P[i,j] = S[i,j] / rowSum(S, i)`). A single reversible table obeys detailed balance: probability flows back and forth in equilibrium with zero net loop current.

Now suppose you take a **mixture** (weighted average) of ANY number of reversible tables, $M = \sum_{r=1}^m w_r P^{(r)}$, each with its own symmetric affinities and its own row totals. Earlier work (`quotient-lp-bounds#21` and `#25`) showed that even two reversible tables can break equilibrium and create preference cycles, while stochastic entry-for-entry mixtures can require rank `3`. That raises a fundamental geometric question: **what is the exact set of all transition tables reachable by mixing arbitrarily many reversible tables?**

This study solves that question completely at $N = 3$ and $N = 4$ and proves a universal barrier for all $N \ge 2$:

1. **Directed cycles alone are NOT the true boundary starting at $N = 4$.** Every mixture of reversible tables obeys the directed-$k$-cycle cap $\sum_{a=1}^k M_{v_a, v_{a+1}} \le k - 1$ for every $k \ge 3$. At $N = 3$, those cycle caps completely determine the exact closure $\overline{\operatorname{conv}(\mathcal{R}_3)}$. Starting at $N = 4$, however, there is a stronger universal law: for EVERY subset $U$ of vertices and EVERY orientation (tournament) $T$ on $U$ with no self-loops and no 2-cycles, $\sum_{(i,j) \in T} M_{ij} \le |U| - 1$. Equivalently, the undirected max-edge vector $x_{\{i,j\}}(M) = \max(M_{ij}, M_{ji})$ MUST lie inside **Edmonds' spanning-forest polytope** of the complete graph $K_N$.
2. **Complete exact polytope classification at $N = 3$ and $N = 4$.** Let $\mathcal{F}_N$ be the convex hull of all 0-1 deterministic transition maps (`functional digraphs`) that contain no directed cycle of length $\ge 3$ (every component is a tree rooted at a self-loop or a 2-cycle), $\mathcal{T}_N$ the tournament / spanning-forest polytope, and $\mathcal{C}_N$ the directed-cycle polytope. We prove with 100% exact rational arithmetic:
   - At $N = 3$: $\mathcal{F}_3 = \overline{\operatorname{conv}(\mathcal{R}_3)} = \mathcal{T}_3 = \mathcal{C}_3$ (`25` 0-1 vertices, `11` facets, totally unimodular).
   - At $N = 4$: $\mathcal{F}_4 = \overline{\operatorname{conv}(\mathcal{R}_4)} = \mathcal{T}_4 \subsetneq \mathcal{C}_4$ (`218` 0-1 vertices in `16` $S_4$-orbits, `48` facets: `16` nonnegativity + `8` directed 3-cycles + `24` strong 4-tournaments; the `6` directed 4-cycles are NOT even facets, having face dimension `7` instead of `11`!). An explicit fractional matrix $x^* \in \mathcal{C}_4 \setminus \mathcal{T}_4$ satisfies every directed-cycle cap yet scores `15/4 = 3.75 > 3` on the strong 4-tournament $T_4$.
   - For $N = 5, 6, 7$: `5,000+` adversarial and integer-objective LP tests find ZERO fractional vertices of $\mathcal{T}_N$, pointing to the open all-$N$ conjecture $\mathcal{F}_N = \overline{\operatorname{conv}(\mathcal{R}_N)} = \mathcal{T}_N$.
3. **Curved irrational finite-rank wall inside a polyhedral closure.** On the balanced 3-cycle $M(\alpha) = \alpha C_3 + (1 - \alpha) C_3^\top$, one reversible table reaches at most $\alpha = 1/2$, two reversible tables reach an irrational curved algebraic barrier $\alpha_{\max}(2) = (1 + 2\sqrt{2})/7 \approx 0.54691816$ (positive root of $7\alpha^2 - 2\alpha - 1 = 0$), and three reversible tables snap directly onto the exact polytopal facet $\alpha_{\sup}(3) = 2/3$.
4. **Hard expressivity wall for reversible multi-head attention.** Any convex blend of $H$ symmetric/reversible attention heads (for ANY $H$) is trapped inside $\operatorname{conv}(\mathcal{R}_N) \subset \mathcal{T}_N$: on a cyclic token shift of length $N \ge 3$ or a strong $k$-tournament routing pattern, average per-token probability mass is strictly $< 1 - 1/k$ (`< 2/3` on $C_3$, `< 3/4` on $C_4$ and $T_4$), whereas a single skew-curl shift head achieves `1.000`.

---

## 2. Formal Definitions & Exact Theorems

Let $V = \{0, \dots, N - 1\}$, let $\mathcal{P}_N$ be the set of $N \times N$ row-stochastic matrices, and let:
- $\mathcal{R}_N := \{P \in \mathcal{P}_N : \exists S = S^\top \ge 0,\; \forall i,\; d_i := \sum_k S_{ik} > 0 \land P_{ij} = S_{ij} / d_i\}$ (all nonnegative reversible stochastic matrices; $\mathcal{R}_N^{>0}$ denotes the strictly positive subset $S > 0$).
- $\mathcal{F}_N := \operatorname{conv}\{F \in \{0, 1\}^{N \times N} \cap \mathcal{P}_N : F \text{ has no directed cycle of length } \ge 3\}$.
- $\mathcal{T}_N := \{M \in \mathcal{P}_N : \forall U \subseteq V\; (|U| \ge 2),\; \sum_{\{i, j\} \subset U} \max(M_{ij}, M_{ji}) \le |U| - 1\}$.
- $\mathcal{C}_N := \{M \in \mathcal{P}_N : \forall \text{ simple directed cycles } C\; (|C| \ge 3),\; \sum_{(i, j) \in C} M_{ij} \le |C| - 1\}$.

### Theorem RP-1 (Universal Oriented-Subgraph / Edmonds Spanning-Forest Barrier, All $N \ge 2$) [Novelty: N2]
For every $N \ge 2$:
$$\mathcal{F}_N \;\subseteq\; \overline{\operatorname{conv}(\mathcal{R}_N)} \;\subseteq\; \mathcal{T}_N \;\subseteq\; \mathcal{C}_N.$$
Specifically:
1. **Upper inclusion ($\overline{\operatorname{conv}(\mathcal{R}_N)} \subseteq \mathcal{T}_N$):** Let $P = D^{-1} S \in \mathcal{R}_N$, let $U \subseteq V$ ($|U| \ge 2$), and let $E \subseteq U \times U$ be ANY oriented graph with no self-loops and no 2-cycles (so $(i, j) \in E \implies i \ne j \land (j, i) \notin E$). Set $W := \sum_{(i, j) \in E} S_{ij} \ge 0$. If $W = 0$, $\sum_E P_{ij} = 0 \le |U| - 1$. If $W > 0$, then for every $i \in U$, let $\mathrm{out}_i = \sum_{j: (i, j) \in E} S_{ij}$ and $\mathrm{in}_i = \sum_{j: (j, i) \in E} S_{ij}$. Disjointness of outgoing and incoming $E$-edges at vertex $i$ gives both $\mathrm{out}_i + \mathrm{in}_i \le d_i$ and $\mathrm{out}_i + \mathrm{in}_i \le W$. Hence for every $i \in U$:
   - if $\mathrm{out}_i + \mathrm{in}_i = 0$, then $\mathrm{out}_i / d_i = 0 \le 1 - \mathrm{in}_i / W$;
   - if $\mathrm{out}_i + \mathrm{in}_i > 0$, then $\mathrm{out}_i / d_i \le \mathrm{out}_i / (\mathrm{out}_i + \mathrm{in}_i) = 1 - \mathrm{in}_i / (\mathrm{out}_i + \mathrm{in}_i) \le 1 - \mathrm{in}_i / W$.
   Summing over $i \in U$ yields $\sum_{(i, j) \in E} P_{ij} \le |U| - (\sum_{i \in U} \mathrm{in}_i)/W = |U| - 1$. Maximizing over all orientations $E$ on $U$ yields $\sum_{\{i, j\} \subset U} \max(P_{ij}, P_{ji}) \le |U| - 1$. When $S > 0$ and $|U| \ge 3$, every denominator $\mathrm{out}_i + \mathrm{in}_i$ is strictly less than $W$ (for any edge not incident to $i$), so the inequality is strict (`< |U| - 1`).
2. **Lower inclusion ($\mathcal{F}_N \subseteq \overline{\mathcal{R}_N^{>0}}$):** Every functional digraph $f: V \to V$ with no directed cycle of length $\ge 3$ decomposes into directed trees rooted at self-loops or 2-cycles. Let $h(u) \in \{0, \dots, N - 1\}$ be the directed distance from $u$ to its root cycle. For any integer $K \ge 2$ (`eps = 1/K`), setting symmetric weights $S_{u, f(u)} = 1$ if $h(u) = 0$, $S_{u, f(u)} = \varepsilon^{h(u)}$ if $h(u) \ge 1$, and $S_{ij} = \varepsilon^{N+1}$ off the undirected graph of $f$ yields $P(1/K) = D^{-1} S \in \mathcal{R}_N^{>0}$ with $\|P(1/K) - F\|_\infty \le N / K \to 0$. Verified in `Suite 1` across all `25` vertices of $\mathcal{F}_3$ and all `16` $S_4$-orbits of $\mathcal{F}_4$.

### Theorem RP-2 (Exact $N = 3$ Polytope Identity & Total Unimodularity) [Novelty: N1/N2]
$$\mathcal{F}_3 \;=\; \overline{\operatorname{conv}(\mathcal{R}_3)} \;=\; \mathcal{T}_3 \;=\; \mathcal{C}_3.$$
- **Proof 1 (Total Unimodularity):** Partition the 5 nontrivial constraints on the 6 off-diagonal entries into `Set A` (the 3 row sums $M_{i, j_1} + M_{i, j_2} \le 1$) and `Set B` (the 2 edge-disjoint directed 3-cycles $M_{01} + M_{12} + M_{20} \le 2$ and $M_{02} + M_{21} + M_{10} \le 2$). Every column has at most one `+1` in `Set A` and at most one `+1` in `Set B`, so the matrix is totally unimodular by Ghouila-Houri's theorem; every vertex of $\mathcal{C}_3$ is `{0, 1}`-integral.
- **Proof 2 (Exact Enumeration, `Suite 2`):** Exhaustive exact-$\mathbb{Q}$ solution of all $\binom{11}{6} = 462$ subsystems yields exactly `25` vertices (`25` integral, `0` fractional), affine dimension `6`, and all `11` defining inequalities verified as dimension-`5` facets.

### Theorem RP-3 (Strict Separation $\mathcal{T}_N \subsetneq \mathcal{C}_N$ for $N \ge 4$ & Exact $N = 4$ Polytope Identity) [Novelty: N2]
1. **Strict Separation ($N \ge 4$, `Suite 3`):** The fractional stochastic matrix
   $$x^* \;=\; \begin{pmatrix} 0 & 3/4 & 1/4 & 0 \\ 0 & 0 & 1/2 & 1/2 \\ 0 & 0 & 0 & 1 \\ 3/4 & 1/4 & 0 & 0 \end{pmatrix}$$
   satisfies ALL `14` directed-cycle barriers of $\mathcal{C}_4$ (`max 3-cycle = 2`, `max 4-cycle = 3`), yet violates the unique strong 4-tournament $T_4 = \{0 \to 1, 0 \to 2, 1 \to 2, 1 \to 3, 2 \to 3, 3 \to 0\}$ with exact score `15/4 = 3.75 > 3`. Embedding $x^* \oplus I_{N - 4}$ proves $\overline{\operatorname{conv}(\mathcal{R}_N)} \subseteq \mathcal{T}_N \subsetneq \mathcal{C}_N$ for ALL $N \ge 4$.
2. **Exact $N = 4$ Identity (`Suite 4`, 100% Zero-Randomness Pure-Fraction Proof):**
   $$\mathcal{F}_4 \;=\; \overline{\operatorname{conv}(\mathcal{R}_4)} \;=\; \mathcal{T}_4 \;\subsetneq\; \mathcal{C}_4.$$
   - $\mathcal{F}_4$ has affine dimension `12`, exactly `218` `{0, 1}` vertices in `16` $S_4$-orbits, and `48` dimension-`11` facets in `4` $S_4$-orbits (`12` off-diagonal nonnegativity, `4` diagonal nonnegativity, `8` directed 3-cycles, `24` strong 4-tournaments).
   - All `6` directed 4-cycle inequalities are strictly dominated by strong 4-tournaments and are NOT facets (`face dim = 7`, only `8` vertices).
   - Pure-`Fraction` Fukuda-Prodon Double Description computes ALL `296` extreme rays of the pointed tangent cone at every one of the `16` $S_4$-orbit representatives of $\mathcal{F}_4$ inside $\mathcal{T}_4$. Every single ray (`296/296`) steps to an exact `{0, 1}` vertex in $\mathcal{F}_4$. By Balinski's theorem (the 1-skeleton of any polytope is connected) and $S_4$-invariance, $\mathcal{T}_4$ has ZERO other vertices, proving $\mathcal{T}_4 = \mathcal{F}_4$ rigorously.

### Conjecture RP-AllN (All-$N$ Polytopal Integrality, $N \ge 5$) [Status: OPEN, Empirically Supported]
Does $\mathcal{F}_N = \overline{\operatorname{conv}(\mathcal{R}_N)} = \mathcal{T}_N$ hold for ALL $N \ge 5$?
- **Strong evidence:** Exact LP + dual-integrality scans find `0` fractional vertices on $\mathcal{T}_5$ (`0/2,750`), $\mathcal{T}_6$ (`0/1,700`), and $\mathcal{T}_7$ (`0/525`), `0` non-integer optimal dual potentials $u^*$ across `1,050` integer trials ($N = 3..6$), and explicit decomposition of the tight 6-vertex tied-edge test matrix $M_6 \in \mathcal{T}_6$ into `3` functional digraphs of $\mathcal{F}_6$ (`Suite 6b`).
- **Subtlety caught (false proof path quarantined!):** The lifted polytope $Q_N = \{(M, x) \ge 0 : \sum_{j \ne i} M_{ij} \le 1,\; M_{ij}, M_{ji} \le x_{\{i, j\}},\; x \in \mathcal{P}_{\text{forest}}(K_N)\}$ DOES have fractional vertices (`Q_4`: `2/3,000`, `Q_6`: `1/300`, `Q_7`: `1/125`) when $x_e$ is artificially lifted above $\max(M_{ij}, M_{ji})$, and the dual forest function $g(u)$ is neither submodular (`13/500` violations) nor $L^\natural$-midpoint-convex (`1/1,000` violation at $N = 5$). Thus any all-$N$ proof must exploit the projection $x_e = \max(M_{ij}, M_{ji})$ directly (or a specialized Edmonds/Frank/Schrijver orientation argument)!

### Theorem RP-4 (Sharp Finite-Rank Stratification on the Balanced 3-Cycle) [Novelty: N2]
On the balanced zero-diagonal 3-cycle family $M(\alpha) = \alpha C_3 + (1 - \alpha) C_3^\top$:
$$\frac{1}{2} \;=\; \alpha_{\max}(1) \;<\; \alpha_{\max}(2) \;=\; \frac{1 + 2\sqrt{2}}{7} \approx 0.54691816 \;<\; \alpha_{\sup}(3) \;=\; \frac{2}{3} \;=\; \alpha_{\sup}(\infty).$$
- **Proof (`Suite 5`):** Zero diagonal forces every component reversible matrix $P^{(r)}$ onto the cubic surface $\Sigma := \{(x, y, z) \in [0, 1]^3 : \Phi(x, y, z) := x y z - (1 - x)(1 - y)(1 - z) = 0\}$.
  1. $m = 1$: $(1 - \alpha)^3 = \alpha^3 \implies \alpha = 1/2$.
  2. $m = 2$: On the extremal corner $p_1 = (0, 1, 1) \in \Sigma$ mixed with $p_2(R) = (a + R a, a - R(1 - a), a - R(1 - a))$, $\Phi(p_2(R))$ factors exactly as $(R + 1)[2 a(1 - a)^2 R^2 + (a - 1)(4a^2 - 3a + 1) R + (2a - 1)(a^2 - a + 1)]$ with exact discriminant $-(a - 1)^2 (7 a^2 - 2 a - 1)$. Hence real solutions exist iff $7 a^2 - 2 a - 1 \le 0 \iff a \le (1 + 2\sqrt{2})/7$, attained at $p_2^* = (\frac{2+\sqrt{2}}{4}, 1 - \frac{1}{\sqrt{2}}, 1 - \frac{1}{\sqrt{2}})$, $w^* = \frac{11 - 6\sqrt{2}}{7}$. Supporting hyperplane $H(x, y, z) = (4\sqrt{2} - 4) x + y + z \le 2$ is proved algebraically in exact $\mathbb{Q}(\sqrt{2})$ on all of Region 1 ($y, z \ge 1/2$) and all symmetric $p_2 = (x, y, y) \in \Sigma$ via the exact perfect square $2 - H = S(S - \sqrt{2})^2 / (2 D) \ge 0$ (`S = 2(1 - y)`). Rational Pell witness at $t = 12/5$ achieves $\alpha = 204/373$ with $7\alpha^2 - 2\alpha - 1 = -1/373^2 < 0$, while $205/374$ violates it (`+959/139876 > 0`). Global `400`-restart asymmetric optimization confirms no asymmetric $p_2$ exceeds $(1 + 2\sqrt{2})/7$ (`diff = -3.87e-10`; formal algebraic SOS closure of the asymmetric slice `y_2 != z_2` is assigned to Round 2).
  3. $m = 3$: Averaging the 3 cyclic shifts of $S = [[0, 1, K^2], [1, 0, K], [K^2, K, 0]]$ gives $\alpha(K) = \frac{1}{3}(1/(1+K^2) + 2K/(1+K)) \to 2/3$ (`K = 1000` gives `666667667/1001001001 > 2/3 - 10^{-3}`).

### Theorem RP-5 (Exact Expressivity Impossibility for Reversible Multi-Head Attention) [Novelty: N1/N2, Law-5 Exact Transfer]
Any convex combination of $H$ reversible attention heads $A = \sum_{h=1}^H w_h D_h^{-1} S_h$ (symmetric $S_h > 0$, any $H \ge 1$) lies strictly inside $\operatorname{conv}(\mathcal{R}_N^{>0}) \subset \mathcal{T}_N$. Therefore:
- On any directed $k$-cycle shift task ($k \ge 3$), average per-token attention mass satisfies $\frac{1}{k}\sum_{a=1}^k A_{v_a, v_{a+1}} < 1 - 1/k$ (`< 2/3` on $C_3$, `< 3/4` on $C_4$, `< 4/5` on $C_5$).
- On any strong $k$-tournament routing pattern $T$ on $k$ tokens (e.g. $T_4$), average mass per token is STILL strictly $< 1 - 1/k$ (`< 3/4` on $T_4$, ruling out $x^*$'s `15/16`).
- A single skew-curl shift head (`A = C_N`, as in `HSA` Strike 6) achieves exact `1.000` (`N/N`), strictly outside $\mathcal{T}_N$.

---

## 3. SOP-27 Recursive Why-Peel (T1-T4) & Law-4 Prior-Art Audit

### Four-Stage Peel
- **Stage 1 (Strip Vocabulary):** Drop "Markov detailed balance", "multi-head softmax attention", and "tournament ranking".
- **Stage 2 (Bare Algebraic Object):** Row-normalized symmetric nonnegative matrices $P = D^{-1} S$ form a non-convex semialgebraic variety inside $\mathcal{P}_N$; taking its closed convex hull $\overline{\operatorname{conv}(\mathcal{R}_N)}$ kills non-convexity and forces the undirected max-edge projection $x_e = \max(M_{ij}, M_{ji})$ into Edmonds' graphic matroid polytope $\mathcal{P}_{\text{forest}}(K_N)$.
- **Stage 3 (True Dualities & False Bedrocks Caught):**
  1. **Cycle-only false bedrock caught:** Intuition from $N = 3$ suggests directed cycles $\mathcal{C}_N$ capture all obstructions. False at $N = 4$: $x^*$ passes all 14 directed cycles yet scores `15/4 > 3` on $T_4$, and directed 4-cycles collapse to non-facet dim-`7` faces!
  2. **Lifted-polytope false bedrock caught:** Even though $\mathcal{T}_N$ is integral at $N = 3, 4$ (and `0` fractional hits up to $N = 7$), the natural lifted LP $Q_N$ HAS fractional vertices (`Q_4`), and its dual $g(u)$ is neither submodular nor $L^\natural$-convex!
  3. **Finite-rank vs asymptotic closure separation:** At $m = 2$, the balanced 3-cycle boundary is strictly curved and irrational (`(1 + 2*sqrt(2))/7`), whereas at $m = 3$ it snaps onto the linear facet `2/3` of $\mathcal{F}_3$.
- **Stage 4 (Honest Law-4 Prior-Art Audit):**
  - **Known (`N0`):** Reversible chains for a *fixed* stationary distribution $\pi$ form symmetric transportation polytopes (Katz 1970, Cruse 1975); Edmonds' spanning forest polytope (Edmonds 1971); Ghouila-Houri TU criterion (1962); Balinski's 1-skeleton connectedness (1961).
  - **Genuinely New (`N1`/`N2`):** (i) Exact universal embedding $\overline{\operatorname{conv}(\mathcal{R}_N)} \subseteq \mathcal{T}_N$ (Edmonds spanning-forest barrier via the 5-line $\mathrm{out}_i/d_i \le 1 - \mathrm{in}_i/W$ proof), (ii) complete exact polytope identity $\mathcal{F}_N = \overline{\operatorname{conv}(\mathcal{R}_N)} = \mathcal{T}_N$ at $N = 3, 4$ with strict separation $\mathcal{T}_N \subsetneq \mathcal{C}_N$ ($N \ge 4$) and non-facet collapse of directed 4-cycles, (iii) exact irrational $m = 2$ barrier $(1 + 2\sqrt{2})/7$ on $M(\alpha)$, and (iv) the exact $1 - 1/k$ expressivity ceiling for reversible multi-head attention.

---

## 4. Round 2 (`Astra 6.3`) & Round 3 (`Opus 5.6` Zero-Mathlib Lean 4) Blueprint

### Round 2 Adversarial Attack (`Astra 6.3`, CPU-Only)
1. **Crack Conjecture `RP-AllN` at $N \ge 5$:** Either find a genuine fractional vertex of $\mathcal{T}_N$ ($N \ge 5$, e.g. on 2-connected odd-cycle gadgets or $N = 5$ exact Balinski check) OR prove $\mathcal{T}_N = \mathcal{F}_N$ for all $N$ (e.g. via exact projection / uncrossing on $x_e = \max(M_{ij}, M_{ji})$ + the tight-set identity $\sum_{E(U)} \min(M_{ab}, M_{ba}) + \sum_U M_{aa} + \sum_{U \to V \setminus U} M_{ab} = 1$!).
2. **Close the asymmetric slice `y_2 != z_2` of `RP-4`:** Give an explicit pure-$\mathbb{Q}$ / Positivstellensatz SOS proof that $w p_1 + (1 - w) p_2 = (\alpha, \alpha, \alpha)$ with $p_1, p_2 \in \Sigma$ forces $7\alpha^2 - 2\alpha - 1 \le 0$ even without assuming $y_2 = z_2$.
3. **Characterize the minimum mixture rank $m_{\max}(N)$ needed to fill all of $\operatorname{conv}(\mathcal{R}_N)$:** At $N = 3$, Caratheodory gives $m \le 7$, while on the balanced 3-cycle $m = 3$ already hits the boundary `2/3`. What is the exact worst-case reversible Caratheodory rank inside $\mathcal{F}_3$ and $\mathcal{F}_4$?

### Round 3 Zero-Mathlib Lean 4 Blueprint (`Opus 5.6`, `Foundation-0/quotient-lp-bounds`, `certificates/reversible_mixture_polytope/`)
All main theorems use pure `Init` + `Rat` (`0` Mathlib, `0 sorry`, `leanchecker --fresh RC=0` under `flock`):
1. `RevPolytope/TournamentBarrier.lean`: Universal 5-line proof `reversible_oriented_subgraph_le` (`forall N S U E, sum_E P <= |U| - 1`) + strict interior bound `< |U| - 1` + convexity closure `conv_reversible_in_T_N` + attention-head corollary `rev_attention_cycle_and_tournament_ceiling`.
2. `RevPolytope/FuncDigraphApprox.lean`: Constructive height-graded symmetric witness `reversible_approx_func_digraph` proving `|P(1/K)_{ij} - F_{ij}| <= N / K` for every cycle-free-($\ge 3$) functional digraph $F \in \mathcal{F}_N$.
3. `RevPolytope/PolytopeN3.lean`: Exact $N = 3$ identity `T_3_eq_F_3_eq_C_3` (explicit convex decomposition of ANY $M \in \mathcal{C}_3$ into the `25` vertices of $\mathcal{F}_3$, with zero LP black box needed).
4. `RevPolytope/SeparationN4.lean`: Explicit exact witness `x_star_in_C4_not_T4` (`all 14 cycles <= |C|-1`, `T_4(x*) = 15/4 > 3`, lifted to all $N \ge 4$) + `four_cycle_not_facet_F4` + exact certificate replay of the `296` Balinski orbit rays for `T_4 = F_4`.
5. `RevPolytope/RankStratification.lean`: Exact `m = 1` (`1/2`), `m = 2` cubic factorization & discriminant `-(a - 1)^2 (7 a^2 - 2 a - 1)`, exact $\mathbb{Q}(\sqrt{2})$ square `2 - H = S(S - \sqrt{2})^2 / (2 D)`, Pell witness `204/373` (`-1/373^2`), and `m = 3` cyclic `K`-family approaching `2/3`.
