# Lean formalization of the near-complete estimate

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the two-sided estimate in Question 6.5 with Claude Sonnet 5.6 in [PR #2805](https://github.com/1337isnot1337/solved-conjectures/pull/2805). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/cdfad035800e468b01df14aa36b42294404c53b4) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51223499167/job/158219206390).

[Lean source](../../lean/Conjectures/UnavoidableNearComplete.lean) · [Statement](README.md) · [Written proof](proof.md)

The module proves the main theorem of the [README](README.md), with no unproved hypothesis. The graph theorem of Bucić, Draganić and Sudakov that the written proof quotes is not assumed. The case that is needed is replaced by a direct argument proved in the module.

## Statement

A family of subsets of the $`n`$ vertices is *unavoidable* for $`r`$ and $`e`$ if all its members have $`r`$ elements and, for every family $`H`$ of exactly $`e`$ sets of size $`r`$, some permutation of the vertices carries every member of the pattern to a member of $`H`$. The pattern may leave vertices isolated, so using permutations of all $`n`$ vertices is no restriction. Copies need not be induced.

For $`m`$ missing edges the comparison function `estimate n r m` is $`n^r`$ when $`m=0`$, and otherwise
```math
\min\left\{n^r,\frac{n^{r+1}\log n}{m}\right\}.
```

The theorem `UnavoidableNearComplete.order_of_magnitude` says the following. For every integer $`r\ge3`$ and real $`0\lt\delta\lt1`$ there are constants $`c,C\gt0`$ and a threshold $`N`$, depending only on $`r`$ and $`\delta`$. For all $`n\ge N`$ and all integers $`e`$ with $`\delta\binom nr\le e\le\binom nr`$, put $`m=\binom nr-e`$. Then

* some unavoidable pattern has at least $`c`$ times the estimate many edges
* every unavoidable pattern has at most $`C`$ times the estimate many edges.

**Lean excerpt**

```lean
theorem order_of_magnitude (r : ℕ) (hr : 3 ≤ r) (δ : ℝ) (hδ : 0 < δ) (_h1 : δ < 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ e ≤ n.choose r,
      δ * (n.choose r : ℝ) ≤ e →
      (∃ P : Family n, unavoidable r e P ∧
        c * estimate n r (n.choose r - e) ≤ P.card) ∧
      ∀ P : Family n, unavoidable r e P →
        (P.card : ℝ) ≤ C * estimate n r (n.choose r - e)
```

The definitions and the statement have the form used in the [mission goal](../../integrations/prove2me/missions/unavoidable-near-complete/goal.lean). The theorem `UnavoidableNearComplete.largest_unavoidable_order` gives the same bounds for `largestUnavoidable r n e`, the maximum number of edges of an unavoidable pattern, which is $`\mathrm{un}_r(n,e)`$ in the README.

## Proof

**Upper bound.** `upper_bound` uses the exact counting inequality `UnavoidableUpper.union_bound` from a [neighbouring module](../../lean/Conjectures/UnavoidableUpper.lean). Here the constant $`C=1`$ suffices.

**Few missing edges**, $`r^2m\le n^{9/8}`$. As in the written proof, the pattern consists of all $`r`$-sets that contain a pair of a fixed graph (`lift`). The graph is bipartite. It is the most frequent colour in a colouring of a square grid, chosen by counting so that every colour has a domination property (`exists_dominating`). Hall's theorem then places the graph away from any set of the allowed number of vertex pairs (`place`). The use of a random graph with a domination property follows [Bucić, Draganić and Sudakov, Section 3](https://arxiv.org/pdf/1912.04889). The bipartite form, which allows Hall's theorem in place of a step-by-step embedding, is specific to this module.

**More missing edges**, $`r^2m\ge n^{9/8}`$. The pattern is a disjoint union of equal copies, found greedily as in the written proof, but the copies are different. A copy has three vertex classes of sizes $`z,s,t`$. Its edges are the sets formed by $`r-2`$ vertices of the first class and one vertex of each other class. With $`p=m/\binom nr`$, the size $`z`$ has order $`p^{-1/(r-1)}`$, the size $`s`$ has order $`z\log n`$, and $`t`$ is a power of $`n`$ just below $`n`$. The constants in these orders depend on $`r`$ and $`\delta`$.

* `exists_core` averages over all choices of the first class. For some choice, the proportion of pairs of other vertices that form a missing edge with $`r-2`$ of its vertices is at most the relative density of the missing edges times $`\binom z{r-2}`$.
* `common_neighbours` finds the second class and many common neighbours by a double count.
* `packed_pattern` combines the copies.

This avoids the repeated convexity estimate for complete $`r`$-partite copies in the written proof. The two arguments give the same order.

## Coverage

The uniform two-sided estimate of the README is covered for all sufficiently large $`n`$. It includes $`m=0`$ and all densities $`e/\binom nr`$ from $`\delta`$ to one. The constants are not optimized.

The separate estimate in the README for $`\binom nr-\mathrm{un}_r(n,\binom nr-m)`$ with $`1\le m\le n\log n`$ is **not** formalized.

The theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
