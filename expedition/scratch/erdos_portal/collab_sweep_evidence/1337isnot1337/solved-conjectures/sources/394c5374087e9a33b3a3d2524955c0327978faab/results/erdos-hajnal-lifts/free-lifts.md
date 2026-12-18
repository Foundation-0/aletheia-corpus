# Forcing induced graphs when the second labels are unrestricted

For the [purity reduction](sparse-reduction.md), we allow more choices
than in [Huang, Zhou and Zhou, Definition 3.3](https://arxiv.org/abs/2611.01963v1).
Call a graph a **relaxed lift** of $Q$ if it is obtained as follows.

- Replace each vertex $i$ by $z_i,b_i$ and add an apex adjacent exactly
  to the $z$ vertices.
- For distinct $i,j$, give $z_i z_j$ and $z_i b_j$ exactly the adjacency
  of $ij$ in $Q$.
- Allow arbitrary adjacencies on all pairs of $b$ vertices, and on
  every pair $z_i b_i$.

Thus even a nonedge of $Q$ may become an edge between second labels.
In return we start from a specified index graph. This differs from the
[ordinary lift theorem](iterated-lifts.md), where one starting vertex
suffices under the original restriction.

## Statement

Let $H$ be a graph of order $h\ge3$, $v$ a vertex, and $F=H-v$.
There are a finite lexicographic power $Q$ of $F$ and a finite $N$
such that every sequence of $N$ relaxed lifts starting at $Q$
ends in a graph containing an induced $H$.

The same assertion holds from any starting graph containing $Q$ as
an induced subgraph, by restricting each step to the two labels of
each retained index and the apex. An induced copy persists through
later steps by choosing only the $z$ labels. If $F$ has the Erdős–Hajnal
property, then so does $Q$ by [Alon, Pach and Solymosi](https://doi.org/10.1007/s004930100016).

## Choosing the starting graph

We claim there is a power $Q$ such that, for any auxiliary simple
graph $R$ on the same vertices, either $R$ contains a clique of size
$h$ or some induced copy of $F$ in $Q$ is a stable set in $R$.
The adjacencies of $R$ need not respect those of $Q$.

Write $f=|F|\ge2$. A subset of the $m$-fold lexicographic power
$F^{[m]}$ that contains no induced $s$-fold power, for $m\ge s\ge1$,
has density at most

```math
\sum_{j=0}^{s-1}\binom mj (1/f)^j(1-1/f)^{m-j}.
```

Indeed, among the $f$ first-level fibers at least one contains no
$(s-1)$-fold power in the subset, and all miss the $s$-fold power.
Take the zeroth power to be a singleton. This gives the binomial
recursion with boundary values zero at $s=0$ and one at $s>m$.
For each fixed $s$ the bound tends to zero.

Now prove the claim with clique target $k$ by induction from $k=1$,
when the first power suffices. Let $s$ suffice for $k-1$. Choose $m$
large enough that the preceding bound is less than $1/\binom f2$.
Use $Q=F^{[m+1]}$. Unless there is an $R$-stable transversal of its
$f$ top fibers, every transversal spans an $R$-edge. A uniform
transversal therefore shows that some pair of fibers has $R$-edge
density at least $1/\binom f2$. Some vertex in one fiber has a
neighborhood in the other containing an induced $F^{[s]}$ in $Q$.
Apply induction there. A clique extends by that vertex, and a stable
copy is already enough. This proves the claim for $k=h$.

## Fixing pair adjacencies

Fix any infinite sequence of relaxed lifts from this $Q$. Follow a
tuple of distinct vertices, one for each initial index, at each step
choosing one child of each vertex. An adjacency between two tracked
vertices, whether zero or one, can change only on a step where both
take $b$ children. Call a pair fixed if every future choice of its two
lines of descent preserves its current bit forever. Other pairs are
called flexible. Fixed pairs remain fixed.

Among all descendant tuples inducing the original labeled $Q$, choose
one maximizing the number of fixed pairs. The initial tuple is allowed.
For every flexible pair of this maximizing tuple, **any** descendants
of that pair with its original bit are still flexible. If such descendants
could be fixed, replay the two lines of descent leading to them, always
choosing $z$ on the other vertices. This is possible because the
entire sequence of lifts was fixed in advance. Every other adjacency
is preserved. The selected pair can change along the way but has the
original bit at the end. This would increase the fixed count on a
tuple inducing $Q$, a contradiction.

Color the flexible pairs by making them the edges of $R$ in the
starting-graph claim. There are two cases.

1. An $h$-vertex clique of $R$ allows us to realize any desired graph on those vertices.
   For each incorrect pair, take any finite continuation changing its
   bit and choose $z$ throughout for all other vertices. All other bits
   stay unchanged. The pairs still needing a change retain their original
   bits and therefore remain flexible by maximality. After at most
   $\binom h2$ such operations we have an induced $H$.
2. Otherwise we have a copy of $F$ all of whose pairs are fixed.
   At the next step choose the $z$ child for each neighbor of $v$ in
   $H$, and the $b$ child for each nonneighbor. No pair within $F$
   changes. The apex supplies $v$, giving an induced $H$.

Only finitely many levels were used in either case. If no uniform
$N$ existed, the arbitrarily long sequences avoiding $H$ from this
fixed finite $Q$ would have an infinite branch by König's infinity
lemma. There are only finitely many labeled lifts at each step.
This contradicts the preceding argument and proves the statement.
