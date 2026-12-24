# A lower bound of 1,224 for Conway–99

**Proposition.** In a strongly regular graph with parameters $`(99,14,1,2)`$,
write $g$ for the number of induced $`3\times3`$ rook grids and $n$ for the
number of unordered pairs of disjoint triangles joined by exactly two edges.
Then

```math
n\ge2079-9g,\qquad 50n\ge954g-30294.
```

Consequently $`n\ge1224`$, with equality requiring $`g=95`$.
This sharpens [Davis’s 1,188](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md)
in the sources reviewed. [Reimbayev’s count](https://arxiv.org/pdf/2508.03377v2#page=6)
and [the square count](ENDPOINT.md) then give **at least 210,510 induced
hexagons and at most 978 triangular prisms**. Existence and sharpness are open.

We use the grid and crossing facts from [the first argument](PROOF.md)
and the [red row argument](REFINEMENT.md), with two changes. A single
triangle has the same number of inactive neighbors at each of its three
points. A crossing with just one red line at its center can pay twice
toward the red row count.

## Inactive vertices and a bound on exceptions

Use the local seven-axis graph $`D_p`$ with $`e_p`$ edges and $`m_p`$ disjoint
edge pairs, and write $`M=\sum_p m_p`$. Axis $T$ has degree $`d_T`$, the number
of grids through it. Use $`z,l,r`$ for counts of degree zero, one and six at
the point, and $h$ for the number of isolated edges. For a nongrid pair
$`T,U`$ of axes at $p$ the missing-link counts are $`\delta_T,\delta_U\le2`$
with sum at least two. Put

```math
D=\sum_{p,\{T,U\}\text{ nongrid}}(\delta_T+\delta_U-2)=2(n-2079+9g).
```

The exterior neighbors of the three vertices of $T$ form three fibers of
size twelve, matched bijectively between each pair. Mates in one fiber
are joined by an edge. A vertex is active when it belongs to a triangle
across the three fibers. Matchings preserve the active and inactive sets,
so there are equally many inactive vertices $`a_T`$ in each fiber.
For an axis $U$ at $`p\in T`$ its two other vertices form a mate pair.
Exactly $`\delta_T(T,U)`$ of these are inactive. In fact the images of
one vertex in the other two fibers are adjacent precisely when it is
active. In the other direction $`2-\delta_U`$ counts the matchings that
send this mate pair to a mate pair. These formulas include grid pairs
with both deficits zero. Thus at **each** $`p\in T`$ the local sum of
$`\delta_T`$ is $`a_T`$, and $`n_T=3a_T`$.

We claim that for two nongrid axes $`a_T+a_U\ge4`$ except at most $`D/2`$
times in the whole graph. A single inactive vertex per fiber is impossible
as the three would be matched around a triangle. A sum below four must
therefore have $`(a_T,a_U)=(2,0)`$ or $`(3,0)`$ up to order. Either forces
$`(\delta_T,\delta_U)=(2,0)`$, so an inactive mate pair maps to inactive
mate pairs in the other two fibers.

- For two inactive vertices per fiber the remaining matching also preserves
  the pair. Its composition around the three fibers is a transposition
  since a fixed point would be active. The six vertices form a forbidden
  $`K_{3,3}`$ by the three mate edges and the three matchings.
- For three there is a unique inactive mate pair in each fiber and a
  singleton left over. The third matching must break the pair, since
  otherwise the singletons would be active. At each of the other two
  points of $T$ the resulting nongrid axes have ordered deficits $`(2,1)`$.
  Each costs one unit of $D$. These costs are disjoint. The side with
  deficit two identifies $T$, and the only possible exceptional occurrence
  for that $T$ is at the unique fiber where both outgoing matchings carry
  the inactive mate pair to mate pairs.

Define at each point

```math
A_p=z(z-1)+2[z=2],\qquad
B_p=(z+l)(z+l-1)-2h+2[z+l=2,\ h=0].
```

Write $`A'_p`$ for the sum of $`a_T`$ over the degree-zero axes and $`B'_p`$ for
the sum over degrees zero and one. Among either set of axes each nonedge
contributes at least two to the corresponding sum. The only possible
edges within these sets join two degree-one axes. When there are just two
nonadjacent axes the preceding claim improves two to four except for
the loss of one at an exceptional pair. Thus

```math
\sum_p(8A'_p+6B'_p)\ge\sum_p(8A_p+6B_p)-7D. \tag{1}
```

Indeed a pair can cost at most $`8+6=14`$ across both sums.

## Assigning the two units at a crossing

For a pair of triangles let $c$ count its crossing centers. Set
$`L=4(n-M)`$. Since $`\sum c\ge2M`$, $`L\ge\sum(4-2c)`$.
With $`N_i=\sum_{T:d_T=i} n_T`$, the first crossing bound gives

```math
L\ge 2N_0+N_1=\sum_p(A'_p+B'_p).
```

For a second estimate we still pay two for every degree-zero side.
In each grid with red row $R$ mark degree-one columns when at least two
rows are red, as in [the red row argument](REFINEMENT.md). Index the three
points of $R$ by $j$, with columns $`U_j`$ of degrees $`d_j`$. At point $`q_j`$
put $`k_j=e_{q_j}-5-d_j`$. This counts the other grids meeting this grid
only at $`q_j`$. For each such crossing and every marked column $`i\ne j`$
there is a matched edge of that column. This follows since opposite
matched edges come in pairs and a red edge cannot be matched.

Give this marked side **two** units if $`q_j`$ has only one red axis, and
one otherwise. A claim forces $`c=1`$ by degree one. No claim is repeated
on one side because its unique grid and center determine the transverse
row and the other grid. If both sides claim, the two transverse red rows
are different axes through the center as the two grids meet only there.
Hence at most two units are paid. A degree-zero side forces $`c=0`$ and no
crossing claims. Thus if $J$ is the total of marked payments,
$`L\ge2N_0+J=2\sum A'_p+J`$.

Define weights for the ordered incidences of red rows with columns.
The columns of this table refer to the value of $k$.

| Degree of column | 0 | 1 | at least 2 |
| --- | ---: | ---: | ---: |
| 1 | 0 | 10 | 16 |
| 2, 3, 4 | −8 | −2 | 0 |
| 6 | 0 | 0 | 0 |

Let $`W_p`$ be the sum of these weights over ordered pairs of distinct axes
at $p$ with the first red. If there is no red axis take $`W_p=-8l`$.
We show $`3J\ge\sum W_p`$.

If two or more rows of the grid are red, every degree-one column is marked.
If a column is red, at each marked position $i$ one has $`k_i=0`$.
Otherwise a crossing there would have to match both other column edges,
one red. So in this case the total weight is nonpositive.
With no red column, $`k_j\lt4`$ forces just one red axis at $`q_j`$, since a
second would give four edges on the five remaining axes after deleting
$`R,U_j`$. Put $`f(k)=2k`$ for $`k\lt4`$ and $`f(k)=k`$ otherwise. If $b$ columns
are marked, three times the payments are at least

```math
3\sum_j (b-[d_j=1]) f(k_j).
```

This dominates the three table entries summed over the row, by
[finite enumeration](crossings.py) with $`0\le k_j\le10`$.
Finally if a degree-one column meets just one red row, its weight there is
at most 16 and both its other points have no red axis. Indeed any such
axis would be transverse in its unique grid. The two charges of $-8$ pay
for the lost credit. Columns meeting no red rows incur no positive weights.
Every ordered incidence with a red axis occurs in a unique grid, proving
the estimate.

## Summation

Add six copies of the first bound on $L$ to three copies of the second.
Using (1) yields

```math
36n+7D\ge\sum_p(36m_p+8A_p+6B_p+W_p).
```

For every possible degree profile the summand is at least $`120 e_p-600`$.
The [checker](crossings.py) constructs the 181 graphical degree lists
without a five by adding one vertex with every possible neighborhood.
It tries all possible counts $h$ by replacing $`2h`$ ones by zeros and
testing graphicality. This may include extra smaller $h$ harmlessly.
The only failing list, `0044444`, is [impossible](REFINEMENT.md#the-exceptional-degree-list).
Equality lists are `1111226`, `1112236`, `1122246` and `2222266`.
An independent [C++20 exhaustive check](check_labeled.cpp) over all $`2^{21}=2{,}097{,}152`$ labeled seven-vertex graphs confirms the same four equality lists and sole excluded profile.
As $`\sum e_p=9g`$, substitution of $D$ proves the proposition’s second
inequality. For $`g\le95`$ the first gives at least 1,224. For $`g\ge96`$
the second gives at least 1,226, hence 1,227 by divisibility by three.
The [driver](check_all.py) replays all finite calculations. The geometry
and double counting are written arguments.
