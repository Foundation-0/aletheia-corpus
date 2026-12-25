# Lean formalization: existence of the limit, including the axes

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the existence of the limit with Claude Sonnet 5.6 in [PR #2817](https://github.com/1337isnot1337/solved-conjectures/pull/2817). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/77a8e93d0a4d428fdb5e13e4e4ad307a127b5ba5) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51243959226/job/158287047770).

Source: [RandomClusterRegular.lean](../../lean/Conjectures/RandomClusterRegular.lean).

This formalizes existence and sequence independence of the limit in the [theorem](README.md): for all $`x\gt0`$, $`y\ge0`$ (so $`y=0`$ with $`x\gt0`$ is covered), on the line $`x=0`$ with $`y\gt0`$ for bridgeless graphs, and at the origin. It does not formalize any explicit formula for the limit.

## Main statements

`RandomClusterRegular.universal_limit`: fix $`d\ge2`$ and real $`x\gt0`$, $`y\gt0`$. There is a number $`t`$ such that $`T_G(x,y)^{1/n}\to t`$ along every sequence of simple $`d`$-regular graphs on $`n\to\infty`$ vertices in which, for each fixed $`L`$, the fraction of vertices on a cycle of length at most $`L`$ tends to zero.

**Lean excerpt**

```lean
theorem universal_limit (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t)
```

`RandomClusterRegular.universal_limit_of_pos` gives the same conclusion for all $`x\gt0`$, $`y\ge0`$.

The line $`x=0`$ and the origin:

* `RandomClusterRegular.universal_limit_axis`: the limit exists for $`x=0`$, $`y\gt0`$, if every graph of the sequence is bridgeless.
* `RandomClusterRegular.universal_limit_origin`: at $`x=y=0`$ the limit is zero.
* `RandomClusterRegular.universal_limit_bridgeless`: for bridgeless sequences the limit exists for all $`x\ge0`$, $`y\ge0`$.

**Lean excerpt**

```lean
theorem universal_limit_bridgeless (d : ℕ) (hd : 2 ≤ d) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, ∀ (n : ℕ → ℕ) (G : (i : ℕ) → SimpleGraph (Fin (n i))),
      Tendsto n atTop atTop → (∀ i v, (G i).degree v = d) →
      (∀ L : ℕ, Tendsto (fun i => shortFraction (G i) L) atTop (𝓝 0)) →
      (∀ i u v, (G i).Adj u v → ¬ (G i).IsBridge s(u, v)) →
      Tendsto (fun i => tutteValue (G i) x y ^ (1 / (n i : ℝ))) atTop (𝓝 t)
```

The definitions `components`, `tutteValue` (the subset expansion) and `shortFraction` have the same bodies as those of the Prove2Me mission goal.

## Method

* $`x\ge1`$, $`y\ge1`$, $`(x-1)(y-1)\lt2`$ ([Interpolation.lean](../../lean/Conjectures/RandomClusterRegular/Interpolation.lean)). The component interpolation of [pressure.md](pressure.md) gives $`x\gt1`$, $`y\gt1`$. The lines $`x=1`$ and $`y=1`$ follow from monotonicity in $`x`$ and $`y`$.
* $`x\ge1`$, $`y\gt1`$, $`(x-1)(y-1)\ge2`$ ([TwoSpin.lean](../../lean/Conjectures/RandomClusterRegular/TwoSpin.lean), [FreeEnergy.lean](../../lean/Conjectures/RandomClusterRegular/FreeEnergy.lean), [Comparison.lean](../../lean/Conjectures/RandomClusterRegular/Comparison.lean)). This replaces the appeal in [tutte.md](tutte.md) to Theorem 1.1 of Bencs, Borbényi and Csikvári by a direct argument through a ferromagnetic two-spin model.
* $`0\lt x\lt1`$, $`y\gt1`$, $`d\ge3`$. Sections 1 to 6 of [signed.md](signed.md): [SignedBase.lean](../../lean/Conjectures/RandomClusterRegular/SignedBase.lean), [SignedMarks.lean](../../lean/Conjectures/RandomClusterRegular/SignedMarks.lean), [SignedForest.lean](../../lean/Conjectures/RandomClusterRegular/SignedForest.lean), [SignedError.lean](../../lean/Conjectures/RandomClusterRegular/SignedError.lean), [SignedBound.lean](../../lean/Conjectures/RandomClusterRegular/SignedBound.lean), [SignedRec.lean](../../lean/Conjectures/RandomClusterRegular/SignedRec.lean), [SignedNode.lean](../../lean/Conjectures/RandomClusterRegular/SignedNode.lean), [SignedGraph.lean](../../lean/Conjectures/RandomClusterRegular/SignedGraph.lean), [SignedEnd.lean](../../lean/Conjectures/RandomClusterRegular/SignedEnd.lean).
* $`0\lt x\lt1`$, $`y\gt1`$, $`d=2`$ ([SignedFinal.lean](../../lean/Conjectures/RandomClusterRegular/SignedFinal.lean)). The number of spanning forests is at most $`\binom{n}{k}T_G(x,1)`$, with $`k`$ the number of components, so the limit agrees with the one at $`x=1`$. This replaces the cycle formula of section 9.
* $`0\lt x\lt1`$, $`y=1`$ ([SignedFinal.lean](../../lean/Conjectures/RandomClusterRegular/SignedFinal.lean)). The bounds $`T_G(x,1)\le T_G(x,1+w)\le(1+w)^{dn/2}T_G(x,1)`$ and $`w\downarrow0`$ give existence, without the closed formula of section 7.
* $`x\gt0`$, $`0\le y\lt1`$ ([Activities.lean](../../lean/Conjectures/RandomClusterRegular/Activities.lean)). Tutte's activity expansion gives $`T_G(x,1)\le e^{o(n)}T_G(x,y)`$ for every $`x\gt0`$, along the lines of section 8 of [signed.md](signed.md).

* $`x=0`$, $`y\ge1`$. The signed cluster argument allows $`c=-1-w`$. The pinned sums at that value are limits from $`x\gt0`$, and with no bridges, pinning a neighbour costs at most $`(1+w)/w`$. For $`d=2`$ the forest count above applies.
* $`x=0`$, $`0\lt y\lt1`$ ([Axis.lean](../../lean/Conjectures/RandomClusterRegular/Axis.lean)). Section 8: a representative outside the forest in each chosen cut is moved first in the edge order.
* $`x=y=0`$ ([Axis.lean](../../lean/Conjectures/RandomClusterRegular/Axis.lean)). The alternating sum over edge subsets vanishes.

## Differences from the written proof

* Contraction is recorded by a set of edges that are always present, so no multigraphs appear.
* The limit of the pinned sum is obtained from the limit of its derivative. Its closed form in section 5 is not derived.
* In section 6 the cost of pinning a neighbour of a pinned vertex is proved by one deletion and contraction step, without separating bridges. The extra pins are added greedily, and balls are counted with the bound $`2^R`$.

## Not covered

* All explicit formulas for the limit away from the origin, for every $`d`$ and every range of $`x,y`$, including the formula predicted to the left of one.
* The random-cluster fixed-point formula and the angular counterexample of [limit.md](limit.md).
* Graphs with loops or multiple edges. All statements are for simple graphs.
* The example in section 9 of [signed.md](signed.md) showing that the bridge condition cannot be dropped.
