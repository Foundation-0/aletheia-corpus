# Erdős's triangle threshold at six colors

**Partial result for [Erdős #1011](https://www.erdosproblems.com/1011).** For all $`n\ge372`$, the least number of edges forcing a triangle in an $`n`$-vertex graph of chromatic number at least six is

```math
f_6(n)=\left\lfloor n^2/4\right\rfloor-6n+1.
```

The proof is computer-assisted. The extremal example starts from a 46-vertex, 237-edge graph. The upper bound reduces a priori unbounded graphs to three possible 12-vertex deletions.

[Six-color proof and replay](CONSTANT.md) · [Three-case reduction](SIX.md) · [General theorems](PROOF.md) · [Sources and attribution](PRIOR.md) · [Audit](REVIEW.md)

## General results

Let $`g(r)`$ be the least number of vertices that must be deleted to obtain a bipartite graph, minimized over triangle-free graphs of chromatic number at least $`r`$. Let $`h(k)`$ be the least order of a triangle-free graph of chromatic number at least $`k`$.

- For $`r\ge3`$, we obtain $`h(r-2)\le g(r)\le h(r-2)+1`$. In particular $`g(6)=12`$.
- Among triangle-free graphs on $`n\ge5k`$ vertices requiring at least $`k`$ vertex deletions to become bipartite, the sharp maximum edge count is $`\lfloor(n-k)^2/4\rfloor+k^2`$. The proof classifies all extremal graphs. A stronger inequality uses the independence number of the deleted graph.
- A finite list depending only on $`r`$ evaluates the edge maximum at every order, with an effective transition to a single shifted quadratic. The observation that an exact algorithm exists is due to Simonovits, as reported by Tyomkyn and Uzzell. The general numerical coefficients and the optimal cutoff for six colors remain undetermined here.

## Seven colors and general bounds

The [seven-color census and rainbow criterion](SEVEN.md) give $`g(7)=23`$. The [support bound](SUPPORT.md) gives the maximum of two adjacent shifted quadratics for every chromatic parameter $`r`$ once $`n`$ reaches $`\exp(r\log r+O(r\log\log r))`$. At seven colors the [order-23 census bound](DELETIONS.md) gives a single shifted quadratic for $`n\ge12675`$, with additive correction between $`-191`$ and $`276`$ for the edge maximum. The [87-vertex construction](SMALL-LIFT.md) gives the lower bound from order 108. The exact correction remains open.

The [vertex-cover reduction](COVERS.md) computes that correction in time $`2^{O(h^3)}`$ whenever $`g(r)=h+1`$ and $`h=h(r-2)`$. At seven colors at most 491 labels per side need to be listed explicitly, with a rule for adding the rest. This is a bound on the search description.

## Verification

The [small checks](verify.py) test the deletion inequalities on all labeled triangle-free graphs through order six and check balancing and construction identities. They are separate from the finite proof of the six-color upper bound. The [classification](classify.py), [construction](construction.py) and [upper-bound verifier](upper.cpp) are proof components. See [replay instructions](CONSTANT.md#6-replay).

**Lean status:** none. This written and computational result has no independent mathematical review. See [tracking issue #1344](https://github.com/1337isnot1337/solved-conjectures/issues/1344).

The [seven-color verifier](seven.py) checks [80 certificates](seven-colors.txt) against the published order-22 census. See [reproduction](SEVEN.md#reproduction) for the pinned download and the scope of this dependency. The [construction check](SMALL-LIFT.md#reproduction-and-credit) requires only a C++20 compiler. The [order-23 replay](DELETIONS.md#3-reproduction) uses the published census and [88 more certificates](exceptions23.txt).

## Authors and sources

OpenAI Codex and Cinna Davis. OpenAI Codex contributed the [support](SUPPORT.md) and [vertex-cover](COVERS.md) results and the [seven-color construction](SMALL-LIFT.md) and [deletion estimates](DELETIONS.md). The [source audit](PRIOR.md) credits the prior theorems, and [the census proof](SEVEN.md) identifies the contributions of Jensen, Royle and Goedgebeur.

If you use this work, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), the [specific result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-1011) or proof you used, and [Erdős's original question](https://www.renyi.hu/~p_erdos/1971-25.pdf#page=2). For a claim about the census, please cite [Goedgebeur's paper](https://doi.org/10.1002/jgt.22467) and [the data](https://houseofgraphs.org/TrianglefreeKChrom). Link to Cinna Davis's [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles if author context helps.
