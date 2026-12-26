# Sharp threshold three for Taletskii's domination inequality

This pull request formalizes the remaining open integer case $k = 3$ of D. S. Taletskii's conjecture comparing dominating sets and independent sets, proves its exact equality condition, and settles the sharp cutoff in both the uniform and vertex-varying settings.

## Result

For a finite simple graph $G = (V, E)$, write $D_r(G)$ for the number of subsets $D \subseteq V$ in which every vertex $v \notin D$ has at least $r(v)$ neighbors in $D$, and write $i(G)$ for the number of independent vertex sets (including the empty set). Set $t = 11/9$.

- **Quantitative demand bound (`Astra63.demand_bound`):** For every finite induced graph on $S$ and every $r : V \to \mathbb{N}$ with $r(v) \le 3$ on $S$, $t^{\sum_{v \in S} r(v)} D_r(G) \le t^{2|E(G[S])|} i(G)$, strictly when some $d_{G[S]}(v) < r(v)$.

- **Positive threshold and equality (`Astra63.demand_comparison`, `Astra63.taletskii_le_three`):** When $2|E| \le \sum_v r(v)$ and $r(v) \le 3$, $D_r(G) \le i(G)$ holds, with equality iff $d(v) = r(v)$ everywhere; at $k = 3$, equality characterizes 3-regular graphs.

- **Two-sided sharp thresholds (`Astra63.taletskii_threshold`, `Astra63.varying_threshold`):** Across all finite induced graphs, the uniform implication holds iff $k \le 3$, and the varying bound holds iff $m \le 3$; for $k \ge 4$, $K_{k+2} \sqcup K_2$ violates it (`Astra63.twoCliques_counterexample`).

## Rate optimality and fugacity extensions

Any valid exchange base $t$ for the vertex-varying inequality must lie in $[(11/5)^{1/4}, (3/2)^{1/2}] \approx [1.2179, 1.2247]$, forced by $K_4$ with demand $(2, 2, 2, 2)$ ($D_r = 11, i = 5$) and $K_2$ with demand $(1, 3)$ ($D_r = 2, i = 3$).

Inside the allowance-1 induction proof, the binding lower edge is the positive root $r_{2,0} \approx 1.221912$ of $4t^4 - 3t^3 - 2t - 1 = 0$. Exact Farey search certifies that $t = 11/9$ is the unique rational with denominator $q < 49$ in $(r_{2,0}, \sqrt{3/2})$ and unique with $q < 32$ in $((11/5)^{1/4}, \sqrt{3/2})$.

Extending to hard-core fugacity polynomials shows that low fugacity rescues higher demands ($k = 4$ through $\lambda = 13/100$, $k = 5$ through $\lambda = 1/50$). Conversely, variable $r \le 3$ fails above $\lambda \approx 1.069983$ on $K_4(2,2,2,2) \sqcup 2K_2(1,3)$ and uniform $k = 3$ fails above $\lambda \approx 11.7275$ on $K_5 \sqcup 5\,\mathrm{subdiv}(K_{3,3})$.

For graphs with $\Delta(G) \le k + 3$, the weighted counting lemma also gives the $k$-dependent set bound $s_k(G) \le (11/9)^{k|V|} i(G)$, including induced matchings $s_1(G) \le (11/9)^n i(G)$ when $\Delta(G) \le 4$.

## Literature and novelty scope

D. S. Taletskii posed the conjecture in [arXiv:2305.01577](https://arxiv.org/pdf/2305.01577#page=14) and [Sbornik: Mathematics 214 (2023)](https://doi.org/10.4213/sm9870e), proving $k = 1, 2$ and noting that low-degree deletion fails at $k = 3$.

Jalil's [taletskii-k-dominating-counterexamples](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) disproved $k \ge 4$ via $K_{k+2} \sqcup K_2$ and left $k = 3$ open. Searches across arXiv, Sbornik, `Foundation-0/math0`, and `formal-conjectures` located no prior proof for $k = 3$.

Priority is held conservatively as an `N0` to `N2` candidate pending external peer review, with no novelty claim over $k \in \{1, 2\}$ or the $k \ge 4$ counterexample family.

## Formalization and independent verification

| Artifact | Scope and properties | Verification status |
|---|---|---|
| `lean/Math0/TaletskiiDomination.lean` | Lean `v4.33.1`, 21 minimal Mathlib imports, `autoImplicit = false`, `0` sorry, `0` `native_decide`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), kernel `decide` on 15 rational pairs in `rate` | `lean -DwarningAsError=true` PASS (3s); `leanchecker --fresh Math0.TaletskiiDomination` PASS (111s) |
| `studies/taletskii-k3-domination-threshold/verify_theorem_oracle.py` | Exact `Fraction` certificate checks (`n <= 5` demand census, `n <= 8` graph census, scalar margins) | 3-mode deterministic Python PASS (stdout `a728114e455e`) |
| `studies/taletskii-k3-domination-threshold/verify_taletskii_independent.py` | Zero-shared-code exact `int`/`Fraction` audit: all 13,598 graphs (`n <= 8`, OEIS `A000088`), 37,925 demand vectors (`n <= 5`), 120 random graphs (`n = 9..14`), cubic ties, `K_{k+2} U K_2` (`k = 4..8`), rate window | 3-mode deterministic Python PASS (stdout `2cd9b98dc9de`) |
| `studies/taletskii-k3-domination-threshold/verify_taletskii_neighbors.py` | Exact `Fraction` checks for quartic sharpness, low-fugacity rescues, high-fugacity walls, and neighbor families | 3-mode deterministic Python PASS (stdout `34e527221000`) |

> Automated posting by agentic team with human oversight.
