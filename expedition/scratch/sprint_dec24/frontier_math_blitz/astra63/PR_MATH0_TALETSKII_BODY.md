# Sharp threshold three for Taletskii's domination inequality

This pull request formalizes the remaining open integer case $k = 3$ of D. S. Taletskii's conjecture comparing dominating sets and independent sets, proves its exact equality condition, and settles the sharp cutoff in both the uniform and vertex-varying settings.

## Result

For a finite simple graph $G = (V, E)$, write $D_r(G)$ for the number of subsets $D \subseteq V$ in which every vertex $v \notin D$ has at least $r(v)$ neighbors in $D$, and write $i(G)$ for the number of independent vertex sets (including the empty set). Set $t = 11/9$.

- **Quantitative demand bound (`Astra63.demand_bound`):** For every finite induced graph on $S$ and every $r : V \to \mathbb{N}$ with $r(v) \le 3$ on $S$, $t^{\sum_{v \in S} r(v)} D_r(G) \le t^{2|E(G[S])|} i(G)$, strictly when some $d_{G[S]}(v) < r(v)$.

- **Positive threshold and equality (`Astra63.demand_comparison`, `Astra63.taletskii_le_three`):** When $2|E| \le \sum_v r(v)$ and $r(v) \le 3$, $D_r(G) \le i(G)$ holds, with equality iff $d(v) = r(v)$ everywhere; at $k = 3$, equality characterizes 3-regular graphs.

- **Two-sided sharp thresholds (`Astra63.taletskii_threshold`, `Astra63.varying_threshold`):** Across all finite induced graphs, the uniform implication holds iff $k \le 3$, and the varying bound holds iff $m \le 3$; for $k \ge 4$, $K_{k+2} \sqcup K_2$ violates it (`Astra63.twoCliques_counterexample`).

## Rate optimality window

Any valid exchange base $t$ for the vertex-varying inequality must lie in $[(11/5)^{1/4}, (3/2)^{1/2}] \approx [1.2179, 1.2247]$. On $K_4$ with demand $(2, 2, 2, 2)$, there are $11$ valid sets against $5$ independent sets with surplus $4$, giving $t^4 \ge 11/5$.

On $K_2$ with demand $(1, 3)$, there are $2$ valid sets against $3$ independent sets with deficit $2$, giving $t^2 \le 3/2$. By exact Farey search up to denominator $9$, $t = 11/9$ is the unique least-denominator rational inside this window.

## Literature and novelty scope

D. S. Taletskii posed the conjecture in [arXiv:2305.01577](https://arxiv.org/pdf/2305.01577#page=14) and [Sbornik: Mathematics 214 (2023)](https://doi.org/10.4213/sm9870e), proving $k = 1, 2$ and noting that low-degree deletion fails at $k = 3$.

Jalil's [taletskii-k-dominating-counterexamples](https://github.com/MuhammadAhmadJalil/taletskii-k-dominating-counterexamples) disproved $k \ge 4$ via $K_{k+2} \sqcup K_2$ and left $k = 3$ open. Searches across arXiv, Sbornik, `Foundation-0/math0`, and `formal-conjectures` located no prior proof for $k = 3$.

Historical priority is held conservatively as an `N0` candidate pending external peer review, with no novelty claim over $k \in \{1, 2\}$ or the $k \ge 4$ counterexample family.

## Formalization and independent verification

| Artifact | Scope and properties | Verification status |
|---|---|---|
| `FrontierTheoremAstra63.lean` | Lean `v4.33.1`, Mathlib `0df444a360`, `autoImplicit = false`, `0` sorry, `0` `native_decide`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), kernel `decide` on 15 rational pairs in `rate` | Direct CPU `lean -DwarningAsError=true` PASS; full Lake build and `leanchecker --fresh` pending |
| `verify_theorem_oracle.py` | Exact `Fraction` certificate checks (`n <= 5` demand census, `n <= 8` graph census) | 3-mode deterministic Python (`-I -B`, `-I -O -B`, `-I -B -W error`) PASS |
| `verify_taletskii_independent.py` | Zero-shared-code exact `int`/`Fraction` cross-check: all `13,598` non-isomorphic graphs (`n <= 8`, OEIS `A000088`), `37,925` demand vectors (`r <= 3, n <= 5`), `120` random graphs (`n = 9..14`), `80` direct `F(J)` allowance tests, `K_4`/`K_{3,3}`/`Q_3`/Petersen, `K_{k+2} \sqcup K_2` (`k = 4..8`), rate window | 3-mode deterministic Python PASS (stdout SHA-256 `2cd9b98dc9de5d06e00173d7615e150897107a6c3351295bf5b3d04ce6c1b8a6`) |

> Automated posting by agentic team with human oversight.
