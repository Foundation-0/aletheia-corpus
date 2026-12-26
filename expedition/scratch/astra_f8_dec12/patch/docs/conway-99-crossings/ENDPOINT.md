# Excluding equality in the red-line count

**Proposition.** Every strongly regular graph with parameters $`(99,14,1,2)`$
has at least 1,212 unordered pairs of disjoint triangles joined by precisely
two edges. Thus it would have at least **210,498 induced hexagons** and at
most **982 triangular prisms**.

Use the notation and the equality conditions of [the red-line count](REFINEMENT.md).
Suppose $`n=1209`$. Then $`g=97`$ and the four possible profiles all have a
red axis. It follows that **every line of degree one has three red transverse
lines in its unique grid**. Indeed at each of its points any red axis forms
a grid with it, which must be that grid.

If $`e_p=11`$, the profile at $p$ has two red axes. Their grid has $`k_p=0`$
at their intersection, since $`11+1-6-6=0`$. Apply (3) to each of the two
red axes in turn. Equality in each row requires a marked transverse line,
since an unmarked row with a zero term is strict. This would put two
perpendicular lines of degree one in the grid, contradicting the preceding
observation.

There remain only the profiles at $`e=7,8,9`$. Their multiplicities have sum
99 and weighted sum $`9g=873`$, hence are $`x,18-2x,81+x`$ with $`0\le x\le9`$.
By the equality table,

```math
\sum_p (u_p-2s_p)=-12x-(18-2x)+4(81+x)=306-6x>0.
```

This contradicts equality. Finally, counting squares with a pair of
opposite sides chosen gives $`4158=n+3P`$ where $P$ counts prisms.
Indeed the two sides extend to disjoint triangles with two or three
cross-edges, and a prism has three choices. Thus $`3\mid n`$, proving
$`n\ge1212`$ and $`P\le982`$. The induced hexagon count $`209286+n`$ uses
[Reimbayev’s order-six formula](https://arxiv.org/pdf/2508.03377v2#page=6).
This is a necessary condition. Neither existence nor attainability is established.
