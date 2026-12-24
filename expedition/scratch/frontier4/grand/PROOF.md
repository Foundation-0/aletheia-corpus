# A degree-sensitive bound for a putative Conway graph

**Claim for review.** In an SRG(99,14,1,2), write $g$ for the number of induced $3\times3$ rook grids and $n$ for the number of unordered pairs of disjoint triangles joined by exactly two edges. Then

$$
 n\ge2079-9g,\qquad 2n\ge54g-2871.
$$

In particular $n\ge1206$. The [red-line count](REFINEMENT.md) and [exclusion of equality](ENDPOINT.md) give 1,212. The [stronger crossing count](CROSSINGS.md) gives 1,224, hence at least 210,510 induced hexagons and at most 978 triangular prisms. Existence remains open.

[The Conway-99 project of Cinna Davis](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md) gives $n\ge1188$, including the first inequality above and the crossing count below. The extra constraint here is that two crossing witnesses for the same opposite sides must use **different grids through each side**. A triangle occurring in just one grid therefore weakens the crossing count in a quantifiable way. The [earlier SAT bound of Maciejewski](https://certxiv.org/abs/certxiv%3A2611.00004) was $n\ge495$. This is an N1 candidate relative to the identified sources. No global priority claim or Lean verification is made.

## Grids at a point

Every edge is in one triangle. The neighbors of $p$ form seven disjoint edges, so seven triangles pass through $p$. Form a graph $D_p$ on them by joining two when they occur in a common grid. Write $e_p$ for its size and $m_p$ for the number of unordered pairs of disjoint edges in it.

Every pair of grid vertices has its full common-neighbor quota inside the grid. Every exterior vertex sees at most one grid point, hence exactly one by counting the $9\cdot10=90$ outgoing edges. Any nonadjacent pair inside a grid determines it. Indeed the two common neighbors give a square, completing each side to a triangle gives four further vertices, and the last is the common neighbor of an opposite pair of these four adjacent tips. Thus distinct grids meet in at most a triangle, and any shared edge forces its whole triangle. Consequently $\sum_p e_p=9g$ and the degree of $T$ in $D_p$ equals its number $d_T$ of grids, independent of the choice of $p\in T$.

No $d_T$ equals five. For $T=\{a,b,c\}$, each vertex of $T$ has twelve exterior neighbors, partitioned into mate pairs by their triangles with that vertex. Between any two of the three fibers the edges form a perfect matching. For instance an exterior neighbor of $a$ shares with $b$ the neighbor $a$ and exactly one other, in the fiber of $b$. Each grid on $T$ uses one mate pair in each fiber and matches the three pairs around two triangles. Five grids would leave one pair in each fiber, matched among themselves. If the matchings around the three pairs disagree, the six vertices induce $K_{3,3}$, violating the quota of two common neighbors. Otherwise they complete a sixth grid.

## Missing links at a corner

Take two triangles $T=(p,a_0,a_1)$ and $U=(p,b_0,b_1)$. For $i,j\in\{0,1\}$ let $x_{ij}$ be the common neighbor of $a_i,b_j$ other than $p$. The four vertices are distinct since each has precisely two neighbors among the neighbors of $p$. Put

$$
 \delta_T(T,U)=2-\#\{j:x_{0j}\sim x_{1j}\},
 \qquad
 \delta_U(T,U)=2-\#\{i:x_{i0}\sim x_{i1}\}.
$$

These vanish on an edge of $D_p$. On any nonedge their sum is at least two. To see this, four sign changes present give a grid, while three give a grid missing one edge. A diagonal in either case would give a second triangle on a sign-changing edge.

Here is the integral obstruction for the missing-edge case. With $A$ the graph adjacency matrix and $h$ the indicator of these nine points, $z=(3I-A+J/9)h$ satisfies $Az=-4z$ and $\|z\|^2=7(27-34+9)=14$ by $A^2+A=12I+2J$. It is integral of sum zero. Its positive and negative masses are each at most seven, so the eigenvalue equation precludes any entry of magnitude at least two. The seven positive and seven negative positions have at least four neighbors of opposite sign each. Counting pairs of positives with a common negative gives at least $7\binom42=42$, exhausting all $2\binom72$ possible incidences. But the two endpoints of the missing edge are positive and have a common neighbor of value zero inside the patch, impossible.

For a square, complete the two opposite sides to triangles. The third vertices, called tips, are distinct and off the square. If the tips are nonadjacent this gives exactly one of the $n$ pairs, and conversely the two cross-edges of such a pair form a matching and recover the square. In the square $p,a_i,x_{ij},b_j$, the tip $a_{1-i}$ is linked to the tip on $b_j x_{ij}$ precisely when $x_{1-i,j}\sim x_{ij}$. Indeed $x_{1-i,j}$ is the only possible tip on that side adjacent to $a_{1-i}$ by the common neighbors of $b_j,a_{1-i}$.

Let $n_T$ count pairs using $T$. For a fixed $p\in T$, a missing sign change counted by $\delta_T$ gives two squares with a missing link across $T$. Summing over $p\in T$ counts each such square at the two endpoints of its side in $T$. Therefore

$$
 n_T=\sum_{p\in T}\ \sum_{U\in D_p,\ U\ne T}\delta_T(T,U).
$$

Summing over $T$ gives $2n\ge2\sum_p(21-e_p)$, the first inequality. Now put $w_T=\max(0,2-d_T)$ and $s_p=\sum_{TU\notin E(D_p)}\min(w_T,w_U)$, summed over distinct unordered vertices of $D_p$. Weighting the same count gives

$$
 \sum_T w_T n_T\ge 2\sum_p s_p. \tag{1}
$$

## The capacity of a pair of triangles

Each disjoint edge pair of $D_p$ gives two grids meeting only at $p$. In each grid the four points far from $p$ form a square. A far point sees exactly one point of the other grid, necessarily far since both common neighbors with $p$ are already in its own grid. The resulting bijection matches at least two square edges to square edges, since at most two of four edges can go to nonedges.

Each matched edge gives a crossing square. Its two internal grid sides lie in triangles $T,U$ whose tips $u,v$ are neighbors of $p$ on different triangles through $p$ and hence nonadjacent. This is one of our $n$ pairs. Given the pair, the two cross-edges determine the square and the tips, and the center $p$ determines each grid by a nonadjacent pair consisting of $p$ and an endpoint of its internal side. Thus with $c(T,U)$ the number of centers producing this pair, $2\sum_p m_p\le\sum_{T,U} c(T,U)$, with the latter sum over the $n$ unordered pairs.

There are at most two centers, the common neighbors of $u,v$. If there are two they are nonadjacent, since otherwise their edge belongs to two triangles. In a given grid through $T$, either center would have to be adjacent to the tip $u$ off $T$. There are only two such positions in this grid, and they are adjacent. Thus the centers use distinct grids through $T$ and likewise through $U$. This proves

$$
 c(T,U)\le\min(2,d_T,d_U)
 \le 2-\tfrac12(w_T+w_U).
$$

Combining the summed inequality with (1) gives $2n\ge\sum_p(2m_p+s_p)$.

## The seven-vertex inequality

For every simple seven-vertex graph with no degree five, the above statistics satisfy $2m+s\ge6e-29$. Here is a short exact enumeration. If the degrees are $d_i$, with $z$ zeros and $l$ ones, and $h$ edges joining two ones, then

$$
 m=\binom e2-\sum_i\binom{d_i}2,\qquad
 s=2\binom z2+zl+\binom l2-h.
$$

Build the graphical degree multisets from the empty list, adjoining one vertex with every subset of the old positions as its neighbors, sorting after each step. This is exhaustive by deleting a vertex, since every subset is tried even for repeated degrees. For a fixed multiset the maximum achievable $h$ is the largest $j$ for which replacing $2j$ ones by zeros leaves a graphical multiset. Deleting or inserting $j$ isolated edges proves both directions.

[The checker](verify.py) obtains 342 multisets, 181 without degree five. The minima for $e=0,\ldots,21$ are
`42 30 21 12 10 10 12 14 19 25 32 40 54 68 82 96 114 134 150 – – 210`.
The local inequality is tight for degree lists $1112236$, $1122226$ and $1122246$.

It follows that $2n\ge6\cdot9g-29\cdot99$. For $g\le97$ the missing-link bound gives $n\ge1206$, and for $g\ge98$ the degree bound gives $n\ge1211$. This establishes the claim. Neither bound establishes attainability.

## A further restriction at the lower endpoint

If $n=1206$ then $g=97$ and every nongrid pair at every point has exactly two sign changes present. In this case **every triangle $T$ has $6\mid n_T$**. Moreover the graph on the seven axes at any point whose edges are the nongrid pairs with $\delta_T=\delta_U=1$ has even degree at every axis.

To prove this, fix $T$ and return to its three fibers of size twelve. Call a fiber vertex active if it belongs to a triangle across the three fibers. These triangles are disjoint by the perfect matchings. Each has one vertex per fiber. Denote their number by $t$.

For a triangle $B$ across the fibers, label its points $b_i$ by the corresponding points $a_i$ of $T$ and denote their mates by $c_i$. Among the $c_i$ there are zero, one or three edges. Exactly two would give a grid missing one edge. If there are three, all three mates are active.

Otherwise consider the two axes $T$ and $(a_i,b_i,c_i)$ at $a_i$. Writing $j,k$ for the other indices, the four far corners are $b_j,b_k$ and the two points matched to $c_i$ across those fibers. This pair of axes cannot be in a grid, since a grid containing them would also contain $B$ and all the $c_i$ by uniqueness of the matchings and mate pairs. The sign changes present are the edge $b_jb_k$, the edge between the two points matched to $c_i$ if it is active, and one further edge for each neighbor $c_i$ has among $c_j,c_k$. The total is two. Thus a mate is active exactly when isolated in this last triple. In every case each $B$ has an odd number of active mates. Summing counts each mate pair with both endpoints active twice, so $t$ is even.

At a point $a_i$ the six other axes correspond to the six mate pairs of its fiber. For such an axis $U$, $2-\delta_T(T,U)$ counts exactly the active vertices in its mate pair, again by the perfect matchings. Consequently $n_T=3(12-t)$ and the number of mate pairs with just one active point is even. These are exactly the split pairs at $T$, proving both assertions.

## Separate status check on Hadamard order 2396

[Robert Hanson, *A Hadamard Matrix of Order 2396*](https://doi.org/10.5281/zenodo.24761030) already supplied a solution. The [compressed primary sign matrix](https://github.com/roberthansonco/hadamard-2396/blob/38b44246668e6ee6ebcd645cd846a0b0334a1224/H_2396.txt.gz) is transcribed losslessly as `H_2396.hex` (one 599-digit hexadecimal number per row, positive signs are one bits, most significant first) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The checker compares digests, requires exactly 2396 rows of 2396 signs and computes every Hamming distance directly by integer XOR. All 2,869,210 unordered row pairs have distance 1198, giving $HH^\top=2396I$. This is verification of prior work, with no discovery credit. The general Hadamard conjecture is unaffected.

Run `python3 -I -B verify.py` in this directory. [Replay](replay.txt) covers the finite steps and the separate sign-matrix check. The combinatorial implications above are written mathematics.
