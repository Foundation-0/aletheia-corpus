# Taletskii `k = 3` Neighbor Excavation & Bare-Operator Convergence (`SOP-22` / `LPI-95`)

**Anchor Theorem:** `FRONTIER_THEOREM_ASTRA63.md` / `FrontierTheoremAstra63.lean` (resolving the sole remaining open case $k = 3$ of D. S. Taletskii's 2023 *Sbornik: Mathematics* domination conjecture: $t^{\sum_v r(v)} D_r(G) \le t^{2|E|} i(G)$ for $0 \le r(v) \le 3$, $t = 11/9$, with equality at $2|E| \le \sum_v r(v)$ iff $d(v) = r(v)$ everywhere).  
**Verification Oracle:** [verify_taletskii_neighbors.py](./verify_taletskii_neighbors.py) (pure stdlib `fractions.Fraction`, `0` floats in certificates, `0` bare `assert`s, `5/5` PASS, `6/6` planted faults caught, `3×` R4 CPU bit-exact `34e527221000208df871b9ae3e196e0defa8ae2494f2fcb8802984e67648ff88`, payload `a1c4b49a345be6dac4236541342fd896426550c33606189cf9507eb822477a2a`).

---

## 1. Lens `U-1` — Exact Sharpness of `t = 11/9` & Extremal Graph Geometry (`m = 0, 1, 2, 3`)

### 1.1 Exact Proof-Window Theorem for the Allowance-1 Induction (`m = 3`)

The anchor proof combines three rational inequalities in $t > 1$:
1. **Lemma 5 (Restoration of deficient vertices $j \in \{0, 1, 2\}$):** $2 > t^3$, $3/2 > t^2$, $5/4 > t$. The binding upper ceiling is $j = 1$:
   $$t_{\text{hi}} \;=\; \sqrt{\frac{3}{2}} \;=\; 1.2247448714\dots \quad \Big(\text{bracket } \tfrac{153093}{125000} < \sqrt{\tfrac{3}{2}} < \tfrac{244949}{200000}\Big).$$
2. **Lemma 4 (Allowance-1 pivot induction across all 15 pairs $(d, h)$ with $0 \le h \le d \le 4$):** On the exceptional pair $(d, h) = (2, 0)$ with one leaving edge ($e_u = 1$) and worst-case ratio-cube vertex $(y_1, y_2) = (1, 1)$, the scalar margin is
   $$M(2, 0; t) \;=\; (2t - 1) - \frac{1}{t^2} - \left(\frac{1}{t^3} - (t - 1)\right) - \left(\frac{1}{t^2} - (t - 1)\right) \;=\; \frac{4t^4 - 3t^3 - 2t - 1}{t^3}.$$
   Its unique positive real root $r_{2,0}$ satisfies the irreducible quartic
   $$P_{2,0}(t) \;=\; 4t^4 - 3t^3 - 2t - 1 \;=\; 0 \;\implies\; r_{2,0} \;=\; 1.2219120844\dots \quad \Big(\text{bracket } \tfrac{152739}{125000} < r_{2,0} < \tfrac{1221913}{1000000}\Big).$$
   Every other $(d, h)$ pair has a strictly smaller threshold (next closest: $(3, 0)$ $5t^5 - 4t^4 - 3t - 1 = 0 \implies 1.220334$; $(1, 0)$ $3t^2 - 2t - 2 = 0 \implies (1+\sqrt{7})/3 = 1.215250$).
3. **Lemma 3 (All-$c \ge 2$ base case):** With $(a, b) = (153/100, 487/500)$, both $tb > 1$ and $ab^5 t^2 > 2$ hold across the entire open window $(r_{2,0}, \sqrt{3/2})$ (e.g. down to $t = 611/500 = 1.2220$, certified with $d_0 = 9$).

**Result (Canonical Minimality of $11/9$):**
- Total proof-window width is only $\sqrt{3/2} - r_{2,0} = \mathbf{0.00283279}$.
- Exhaustive rational search certifies that **`11/9 = 1.222222...` is the UNIQUE rational with denominator `< 49` inside the proof window `(r_{2,0}, sqrt(3/2))`** (next smallest reduced rational: `60/49 = 1.224490`), AND the **unique rational with denominator `< 32`** inside the wider extremal window `((11/5)^{1/4}, sqrt(3/2))` (next: `39/32`, `50/41`, `60/49`).
- Tightening within the induction method can shave at most `0.000310` (`0.025%`) off `11/9`, down to $r_{2,0}$.

### 1.2 Extremal Graph Lower Bound (`K_4` Strictly Beats Anchor §8 T3's `K_5`)

Define $t_{\text{high}}^*(m) = \sup \{ (F(J; c) / i(J))^{1/C(J)} : d_J(v) \le c_v + m,\; C(J) > 0 \}$. Exhaustive verification over all cliques $K_n$ ($2 \le n \le 20$, $1 \le c \le n - 1$) and all $3,119$ finite $(G, r)$ instances on $n \le 4$ establishes:

| Regime $m$ | Extremal Clique ($c \equiv 1$) | Exact $t_{\text{high}}^*(m)$ | Decimal | Gap to $11/9$ |
|---|---|---|---|---|
| $m = 0$ | $K_2$ ($F = 4, i = 3, C = 2$) | $(4/3)^{1/2}$ | `1.15470054` | `-5.52%` |
| $m = 1$ | $K_3$ ($F = 7, i = 4, C = 3$) | $(7/4)^{1/3}$ | `1.20507113` | `-1.40%` |
| $m = 2$ | $K_4$ ($F = 11, i = 5, C = 4$) | $(11/5)^{1/4}$ | `1.21788329` | `-0.355%` |
| **$m = 3$** | **$K_4$ ($F = 11, i = 5, C = 4$)** | **$(11/5)^{1/4}$** | **`1.21788329`** | **`-0.355%`** |
| *(anchor §8 T3)* | *$K_5$ ($F = 16, i = 6, C = 5$)* | *$(8/3)^{1/5}$* | *`1.21672868`* | *`-0.450%`* |

- **Exact Integer Separation:** $(11/5)^5 = 11^5 \cdot 3^4 / (5^5 \cdot 3^4)$ vs $(8/3)^4$:
  $$11^5 \cdot 3^4 \;=\; 13{,}045{,}131 \;>\; 12{,}800{,}000 \;=\; 8^4 \cdot 5^5 \;\implies\; \left(\frac{11}{5}\right)^{1/4} \;>\; \left(\frac{8}{3}\right)^{1/5}.$$
  Because $d_{K_4}(v) = 3 = 1 + 2 \le 1 + 3$, $K_4$ with $r \equiv 2$ ($c \equiv 1$) is admissible in the $m = 3$ Weighted Counting Lemma and strictly improves the lower endpoint over $K_5$ ($r \equiv 3$). Note $n = 4$ is the unique global maximizer of $((1 + n + \binom{n}{2})/(n + 1))^{1/n}$ over all $n \ge 2$.
- **Gap Diagnosis:** The entire `0.004339` (`0.355%`) distance between $K_4$'s $(11/5)^{1/4}$ and $11/9$ decomposes into `0.004029` from the 1-edge vs 2-edge deletion relaxation at $(d=2, h=0)$ ($r_{2,0} - (11/5)^{1/4}$) plus `0.000310` from rational rounding ($11/9 - r_{2,0}$).

---

## 2. Lens `U-1 / U-2` — Hard-Core Partition Function Fugacity Phase Transitions

Generalize $D_r(G)$ and $i(G)$ to the hard-core fugacity polynomials ($\lambda > 0$, weighting omitted vertices $X = V \setminus D$ identically to independent vertices $I$):
$$Z_F(G, r; \lambda) \;=\; \sum_{D\text{ }r\text{-dom}} \lambda^{|V \setminus D|}, \qquad Z_I(G; \lambda) \;=\; \sum_{I \in \mathcal{I}(G)} \lambda^{|I|}.$$
At $\lambda = 1$, $Z_F(G, r; 1) = D_r(G)$ and $Z_I(G; 1) = i(G)$.

### 2.1 Weighted Induction Theorem & Universal Low-Fugacity Rescue (ALL $k \ge 1$!)

Replacing the three lemmas by their exact $\lambda$-weighted counterparts:
- **Weighted Lemma 5 (Restoration):** Deleting $N(v) \cap J$ (at most $j$ vertices) maps independent sets onto $J - N(v)$ with total preimage weight at most $(1 + \lambda)^j$, yielding
  $$Z_I(J + v; \lambda) \;\ge\; \left(1 + \frac{\lambda}{(1 + \lambda)^j}\right) Z_I(J; \lambda), \qquad \text{requiring } 1 + \frac{\lambda}{(1 + \lambda)^j} > t^{m - j}\;\;(0 \le j \le m - 1).$$
- **Weighted Lemma 4 (Allowance-1 pivot):**
  $$Z_F(J; \lambda) \;\le\; Z_F(J - x; \lambda) + \lambda(1 + h\lambda) Z_F(R; \lambda) + \lambda^2 \sum_{u \in U} Z_F(R_u; \lambda), \quad Z_I(J; \lambda) = A + \lambda I,\quad A \ge I + \lambda \sum_{u \in N} I_u.$$
- **Weighted Lemma 3 (All-$c \ge 2$ base):** $Z_I(J; \lambda) \ge a^n b^{2|E|}$ whenever $\frac{1}{ab^{2d}} + \frac{\lambda}{a^{d+1} b^{d(d+1)}} \ge 1$ for $0 \le d < d_0$ ($a b^{2d_0} \le 1$), closing $Z_F(J; \lambda) \le (1 + \lambda)^n \le (a b^{m+2} t^2)^n \le t^C Z_I(J; \lambda)$ once $tb \ge 1$ and $ab^{m+2}t^2 \ge 1 + \lambda$.

**Asymptotic Structural Mechanism ($\lambda \to 0^+$):** Restoration supplies a **linear** ceiling $t_{\text{hi}}(\lambda) = (1 + \lambda)^{1/m} = 1 + \frac{\lambda}{m} + O(\lambda^2)$, whereas clique/induction excess grows **quadratically** as $1 + O(\lambda^2)$ (omitting a single vertex never violates independence; extra admissible sets start at pairs $\lambda^2$). Hence **for EVERY $k \ge 1$, Taletskii's inequality becomes universally TRUE at sufficiently small fugacity $\lambda \le \lambda_{\text{proof}}(k)$** (equivalently, large dominating-set weight $\mu = 1/\lambda$).

**Exact `Fraction`-Certified End-to-End Weighted Theorems (`Suite 2`, `0` floats):**

| Regime | Fugacity $\lambda$ | Rate $t$ | Lemma-3 $(a, b)$ | Cutoff $d_0$ | Result |
|---|---|---|---|---|---|
| $m = 3$ | $1$ (Taletskii) | $11/9$ | $(153/100,\; 487/500)$ | $9$ | Certified (anchor) |
| $m = 3$ | $1$ (tightened) | $611/500$ | $(153/100,\; 487/500)$ | $9$ | Certified (tighter $t$) |
| $m = 3$ | $1/2$ | $1123/1000$ | $(129/100,\; 197/200)$ | $9$ | Certified low-$\lambda$ |
| **$m = 3$** | **$51/50 = 1.02 > 1$** | **$6131/5000$** | **$(39/25,\; 971/1000)$** | **$8$** | **Certified ABOVE $\lambda = 1$!** |
| **$m = 4$** | **$1/10$** | **$511/500$** | **$(107/100,\; 499/500)$** | **$17$** | **`k = 4` RESCUED (+41,055 finite checks)!** |
| **$m = 4$** | **$13/100$** | **$1031/1000$** | **$(217/200,\; 997/1000)$** | **$14$** | **`k = 4` RESCUED up to $\lambda = 0.13$!** |
| **$m = 5$** | **$1/50$** | **$2007/2000$** | **$(203/200,\; 4999/5000)$** | **$38$** | **`k = 5` RESCUED up to $\lambda = 0.02$!** |

### 2.2 Sharp High-Fugacity Phase-Transition Walls (Both Variable AND Uniform `k = 3`!)

Exact polynomial enumeration in `Suite 3` establishes that **Taletskii's $k = 3$ inequality is a finite-fugacity phase**, failing at high fugacity in ALL THREE demand classes:

| Class | Witness Graph & Demands | Order $n$ | $2|E|$ vs $\sum r$ | Exact Difference $Z_F - Z_I$ | Failure Threshold |
|---|---|---|---|---|---|
| $0 \le r_v \le 3$ (minimal) | $2 K_2$, $r = (0, 0, 1, 3)$ | $4$ | $4 = 4$ | $\lambda(\lambda^2 - \lambda - 1)$ | **$\lambda > \varphi = \frac{1+\sqrt{5}}{2} \approx 1.618034$** |
| $1 \le r_v \le 3$ (minimal) | $K_3 \sqcup K_2$, $r = (1, 1, 2, 1, 3)$ | $5$ | $8 = 8$ | $\lambda(\lambda^2 - 2\lambda - 1)$ | **$\lambda > 1 + \sqrt{2} \approx 2.414214$** |
| **$1 \le r_v \le 3$ (sharpest cliff)** | **$K_4(2,2,2,2) \sqcup 2 K_2(1,3)$** | **$8$** | **$16 = 16$** | **$\lambda(6\lambda^3 - 5\lambda - 2)$** | **$\lambda > 1.06998347$** (`-1` @ `1`, `+13803/5e7` @ `1.07`) |
| **Uniform $k = 3$ (collapse!)** | **$K_5 \sqcup 5\,\text{subdiv}(K_{3,3})$** | **$40$** | **$120 = 3n$** | $(1+5\lambda+10\lambda^2)(1+6\lambda+7\lambda^2+2\lambda^3)^5 - (1+5\lambda)(1+7\lambda+11\lambda^2+4\lambda^3)^5$ | **$\lambda > 11.727489$** (`Z_F/Z_I \sim \lambda/16 \to \infty$!) |
| Uniform $k = 3$ (smaller $n$) | $K_5 \sqcup 5\,\text{subdiv}(K_4)$ | $30$ | $90 = 3n$ | $(1+5\lambda+10\lambda^2)(1+4\lambda+\lambda^2)^5 - (1+5\lambda)(1+5\lambda+3\lambda^2)^5$ | $\lambda > 109.148795$ ($Z_F/Z_I \sim 2\lambda/243 \to \infty$) |
| Uniform $k = 4$ | $K_6 \sqcup K_2$ (Jalil) | $8$ | $32 = 4n$ | $\lambda(3\lambda - 2)$ | $\lambda > 2/3$ |
| **Uniform $k = 4$ (tightest)** | **$2 K_6 \sqcup 3 K_1$** | **$15$** | **$60 = 4n$** | $(1+6\lambda+15\lambda^2)^2 - (1+6\lambda)^2(1+\lambda)^3$ | **$\lambda \in (0.300181,\; 3.193994)$** |
| Uniform $k = 5$ | $(K_7 - e) \sqcup K_1$ | $8$ | $40 = 5n$ | $\lambda(-1 + 3\lambda - \lambda^2)$ | **$\lambda \in (\varphi^{-2}, \varphi^2) = (0.381966,\; 2.618034)$** |

**Key Structural Discovery:**
1. **Variable-demand $k = 3$ sits within `5%` of its fugacity cliff:** $\lambda_c^{\text{var}}(3) \in [1.02,\; 1.0699835]$. Taletskii's $\lambda = 1$ point lies just below a sharp phase boundary!
2. **Uniform $k = 3$ ALSO breaks at high fugacity:** Subdividing a single edge of a cubic bipartite graph ($K_{3,3}$) creates a deficit-$1$ gadget (`Q = 1`) with $\alpha(\text{subdiv}(K_{3,3})) = \alpha(\text{subdiv}(K_{3,3}) - v) = 3$, forcing $Z_I/Z_F \to 2$ (bounded constant as $\lambda \to \infty$), whereas $K_5$ (`P = 5`) grows linearly as $Z_F/Z_I \sim 2\lambda$. Combining $K_5 \sqcup 5\,\text{subdiv}(K_{3,3})$ gives exact average degree $3$ and $Z_F/Z_I \sim \lambda/16 \to \infty$, pinning $\lambda_c^{\text{unif}}(3) \in [1.02,\; 11.7275]$.
3. **Uniform $k = 4$ critical window bracketed:** $\lambda_c^{\text{unif}}(4) \in [0.13,\; 0.300181]$.

---

## 3. Lens `U-2` — Neighbor Combinatorial Generalizations (`Suite 4`)

| Combinatorial Family | Relation to Anchor Weighted Lemma | Exact Status & Bounds |
|---|---|---|
| **$k$-Dependent Sets / Induced Matchings $s_k(G)$** (subsets $X$ with $\Delta(G[X]) \le k$) | **Direct Corollary of Lemma 2** (`c_v \equiv k` uniform, requiring $\Delta(G) \le k + 3$). | **NEW BOUND:** For every graph with $\Delta(G) \le k + 3$, **$s_k(G) \le (11/9)^{k|V|} i(G)$**. At $k = 1$ (induced matchings, $\Delta \le 4$): **$s_1(G) \le (11/9)^n i(G)$**, certified across all `1,099` graphs ($n \le 5, \Delta \le 4$) and within `0.355%` of $K_4$'s $(11/5)^{n/4}$. |
| **$k$-Defective 2-Colorings $c_2^{(k)}(G)$** (partitions $V = X \sqcup D$ with $\Delta(G[X]), \Delta(G[D]) \le k$) | Every $k$-defective 2-coloring restricts $X$ to a $k$-dependent set: $c_2^{(k)}(G) \le s_k(G)$. | **BOUNDED:** For $\Delta(G) \le k + 3$, $c_2^{(k)}(G) \le s_k(G) \le (11/9)^{k|V|} i(G)$ (`1,099` checks at $k = 1, n \le 5$). |
| **Total $k$-Domination $D_k^{\text{tot}}(G)$** (EVERY $v \in V$, including $v \in D$, has $\ge k$ neighbors in $D$) | Exact Structural Collapse (NO $k = 3$ barrier!). | **COLLAPSE THEOREM:** For ALL $k \ge 1$ and $2|E| \le k|V|$, $D_k^{\text{tot}}(G) = 1$ (only $D = V$) if $G$ is $k$-regular, and $0$ otherwise. Strictly $D_k^{\text{tot}}(G) < i(G)$ for every nonempty graph (`4,032` checks across $n \le 5, k = 1..5$). |
| **Distance-2 $k$-Domination $D_k^{(2)}(G)$** (each $v \notin D$ has $\ge k$ neighbors in $D$ within $G^2$) | **Law-5 Obstruction:** $G^2$ explodes degree sum quadratically ($\sum d_{G^2} \gg 2|E(G)|$), destroying linear budget conservation $P - Q = 2|E| - \sum r$. | **FAILS AT $k = 2$, $n = 4$, AVG DEG $3/2 \le 2$:** $K_{1,3}$ has $2|E| = 6 \le 8$ yet $K_{1,3}^2 = K_4$, giving $D_2^{(2)}(K_{1,3}) = 11 > i(K_{1,3}) = 9 > i(K_{1,3}^2) = 5$ (and $K_{1,5}$ gives $57 > 33 > 7$ at avg deg $5/3$). At $k = 1, 2|E| \le |V|$, `0` failures occur for $n \le 5$ (while $P_3$ fails at avg deg $4/3$: $7 > 5 > 4$). |

---

## 4. Lens `U-3 / U-4` — Label-Stripped Bare-Operator Cross-Pollination (`portal_ingest_interpose.py`, Strict Law 5)

**Bare Operator (labels stripped):** Hereditary sub-additive local budget $c_v$ fixed prior to vertex deletion ($d_J(v) \le c_v + m$ invariant under induced subgraphs) $\to$ multiplicative potential $F(J) \le t^{\sum c_v} i(J)$ proved by minimizing a linear functional over the Boolean ratio cube $\{0, 1\}^{|U|}$ at a minimum-degree boundary pivot with a 1-edge exit cut + closed-component base exact count + exponential deficit restoration ($1 + \lambda(1+\lambda)^{-j} > t^{m-j}$).

Running `tools/portal_ingest_interpose.py` against the bare operator hit `4/7` lexical pillars (`optimization_quantization`, `architecture_silicon`, `historical_heritage`, `verification_swarm`) and `0` lexical hits on `bio_connectome`, `physical_engineering`, `pure_math_formal`, surfacing RAG neighbors `P612` (Lean 4 1-extension), `P566` (`rigid-realizations#23`), `P585` (IQP $\mathbb{F}_2$ cycle-space), and `P010` (Schur/fiber elimination). Applying strict **Law 5 (Mathematical Operator Honesty — ZERO forced metaphors)**:

| Ecosystem Pillar / Repo | Classification | Exact Operator Assessment |
|---|---|---|
| **`Foundation-0/quotient-lp-bounds` & `math0`** | **TRUE EXACT-OPERATOR TRANSFER** | Astra's Lemma 4 minimizes a linear margin over the Boolean ratio cube $I_u/I \in [0, 1]$ subject to a single exit-edge facet cut ($e_u = 1$) — the exact finite-LP vertex-minimization / Farkas dual structure formalized in `math0#348/#350` and `quotient-lp-bounds`. **Concrete `math0` PR targets:** pure-`Init` Lean 4 proofs of (i) quartic tightness $P_{2,0}(t) = 4t^4 - 3t^3 - 2t - 1$ + $K_4$ $(11/5)^{1/4} > K_5$ $(8/3)^{1/5}$, (ii) weighted low-fugacity $k = 4$ rescue at $\lambda = 1/10$ ($t = 511/500$), and (iii) induced-matching bound $s_1(G) \le (11/9)^n i(G)$ ($\Delta \le 4$). |
| **`[REDACTED_SECRET:private_org_ref]` (`LPI-359`)** | **TRUE ALGEBRAIC TRANSFER ($\mathbb{Z}[\varphi]$)** | The golden ratio $\varphi$ ($\lambda^2 - \lambda - 1 = 0$) emerges **unforced** as BOTH the exact minimal variable-demand $r \le 3$ fugacity wall ($2 K_2, r=(0,0,1,3)$: $Z_F - Z_I = \lambda(\lambda^2 - \lambda - 1)$) AND the exact $k = 5$ failure window $(\varphi^{-2}, \varphi^2)$ of $(K_7 - e) \sqcup K_1$, alongside the cycle hard-core growth root $(1+\sqrt{1+4\lambda})/2$. Clean algebraic bridge into `DefinitionMasterTheorem.lean`'s $\mathbb{Z}[\varphi]$ invariants. |
| **`Moissanite-Labs/kernels` / `BronzeDial`** | **PARTIAL STRUCTURAL PARALLEL (NON-ISOMORPHIC)** | Fixing allowance $c_v = d(v) - r(v)$ before vertex deletion so $d_J(v) \le c_v + m$ stays invariant under restriction parallels `dial::prefetch` fixing slot budget $B = P(a + b)$ invariant under prefix truncation. **Honest limit:** multiplicative exponential counting over $\mathbb{R}_{>0}$ is NOT isomorphic to max-plus $(\mathbb{Z}, \max, +)$ makespan — useful as a design pattern (hereditary invariant freezing), not a theorem transfer. |
| **`WD-CSD` (Kubo–Ando SPD Congruence)** | **`NO_FORCED_BRIDGE` (Law-5 Obstruction)** | Continuous Riemannian matrix geometric mean on $\mathrm{SPD}(D)$ vs discrete vertex-deletion exponential potentials share no operator isomorphism. |
| **`incentre-lattices` / `point-charges` / `rigid-realizations`** | **`NO_FORCED_BRIDGE` (Law-5 Obstruction)** | Continuous Euclidean/spherical geometry; `P566` shares only generic tree-branching bookkeeping, not the hereditary allowance invariant. |
| **`Bayt al-Hikma` / `bio_connectome` / `physical_engineering`** | **`NO_FORCED_BRIDGE` (Honest Null)** | `0` lexical hits on `bio_connectome` & `physical_engineering`; only lexical `"recurrence"` match on `Bayt al-Hikma`. |

---

## 5. Lens `U-5` — Concrete Next Frontier Experiments & Open Questions

1. **Close the `5%` Variable-Demand $k = 3$ Fugacity Gap $\lambda_c^{\text{var}}(3) \in [1.02,\; 1.0699835]$:** Extending the $(2, 0)$ 1-edge exit cut to a 2-step neighborhood case split (resolving $K_4 - e$ and $C_4$ explicitly) should push $\lambda_{\text{proof}}(3)$ closer to $1.07$ — and simultaneously tighten $t_{\text{proof}}^*(3)$ toward $K_4$'s $(11/5)^{1/4} = 1.217883$.
2. **Tighten Uniform $k = 3$ Critical Fugacity $\lambda_c^{\text{unif}}(3) \in [1.02,\; 11.7275]$:** Search cubic graphs $H$ with one subdivided edge ($Q = 1$) minimizing the leading coefficient ratio $\lim_{\lambda \to \infty} Z_I(H)/Z_F(H)$ below $2$ (a gadget achieving ratio $1$ — i.e. $\alpha(H - N[v]) \le \alpha(H - v) - 2$ — would immediately drop the $K_5$ threshold from `11.73` toward `~2`!).
3. **Pure-`Init` Lean 4 Companion Module (`math0`):** Formalize the three sharpest new corollaries (`k=4` low-fugacity rescue at $\lambda = 1/10$, golden-ratio $2K_2$ fugacity wall, and $s_1(G) \le (11/9)^n i(G)$ for $\Delta \le 4$) as a lightweight zero-Mathlib extension of `FrontierTheoremAstra63.lean`.
