# Maximum degree in path-pairable planar graphs

**Partial result on [Problem 16 of Girão, Mészáros, Popielarz and Snyder](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=13).**
See also [Problem 4.2 of the preprint](https://arxiv.org/pdf/1705.06068v1#page=13)
and [issue 1655](https://github.com/1337isnot1337/solved-conjectures/issues/1655).
The upper bound uses a [finite price certificate](fullcells.py).
See [reproduction and author audit](REVIEW.md).

**Lean status:** partial. Only the four-vertex routing fact of Section 3 is formalized; the degree bounds and constructions are not. [Lean scope](FORMALIZATION.md). No independent review is claimed.

A simple undirected graph of even order is path-pairable if every partition
of its vertices into pairs can be joined by pairwise edge-disjoint paths.
The paths may share vertices. The question asks for the least possible
maximum degree $`\Delta_{\min}^p(n)`$ among such planar graphs for all
sufficiently large even $`n`$.

**Theorem.** As even $n$ tends to infinity,

```math
\Delta_{\min}^p(n)=4n/9+O(1).
```

The [integral construction](fullcells.md) uses five hubs and adjacent
pairs of positions along the nine edges of a triangular bipyramid.
An extra constant number of cells on the triangle edges allows
rounding an assignment and routing every pairing. The relaxation to
[half-integral routing](exact-half.md) has leading coefficient $2/5$.

For all even $n\ge4$, the simpler four-hub proof below gives
$\Delta_{\min}^p(n)\le n/2+3$, with $n/2+1$ when $n\equiv4\pmod{12}$.
Compare the $2n/3$ construction of
[Theorem 3 of the paper](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v26i2p18/pdf/#page=4).
The [lower bound and structure theorem](LOWER.md) show that for
any fixed $`c<1/2`$, if the maximum degree is at most $`cn`$
and $`n`$ is large enough, there are five hubs such that all
but $`O_c(1)`$ of the other vertices have exactly two neighbours
among them.
The [square-metric argument](square.md) raises the lower coefficient
from $`2/5`$ to $`4/9`$. Any sequence approaching $`4/9`$ has
asymptotically equal numbers of positions on all nine edges of
a triangular bipyramid. [Finite checks](square.py).
The proof uses an integral obstruction on fourteen positions from
the [earlier rounded bound](exact-lower.md).

These bounds leave the exact value open.

The [five-hub routing theorem](exact-routing.md) gives a planar
construction with $30r$ nonhubs and maximum degree $12r$ for positive
even $r$. It routes every pairing of the nonhubs for which paired
vertices have disjoint sets of hub neighbours, plus some pairs with
a common neighbour. Arbitrary pairings and the hub terminals are
outside its scope. [Finite checks](exact-routing.py).

The [obstruction for separate cells](exact-cells.md) gives
$4n/9-O(1)$ as a lower bound when only boundedly many vertices
have degree above three. The square argument removes that restriction.

For [half-integral routing](exact-half.md), every pair may use
two paths of weight one half, with unit edge capacities.
The sharp leading constant for this relaxation is $2/5$.
For every even $n\ge400$ a simple planar graph of maximum degree
$\lceil 2n/5\rceil-1$ supports **every** pairing this way,
including pairs involving the hubs. The lower bound to within
an additive constant holds even for arbitrary fractional flow.
[Exact finite verifier](exact-half.py).

If you use these results, please cite [the original problem](https://doi.org/10.37236/7291),
[the project](https://itsdavis.com/) and the specific proof or verifier you used.
Credit Cinna Davis for directing the research and identify the Codex contribution
as detailed in the [audit](REVIEW.md). When author context helps, see
[GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

## 1. The four-hub graph and its local routes

Start with a plane $`K_4`$ and call its vertices hubs. Put $`m=(n-4)/2`$.
Distribute $`m`$ cells over the six hub edges, with $`m_e`$ cells
on edge $`e`$. First divide $`m`$ as evenly as possible over the three
pairs of opposite edges. Divide each share as evenly as possible
between the two edges. When all three shares are odd, choose the
three edges receiving an extra cell to form a triangle.

A cell on $`uv`$ consists of two new vertices $`x,y`$, the edge
$`xy`$ and the four edges from these vertices to $`u,v`$. Keep
all six original edges. To draw a cell, put $`x`$ in a triangular
face on $`uv`$, join it to $`u,v`$, and put $`y`$ inside
$`uvx`$. Join $`y`$ to all three vertices of that triangle.
For more cells one may use the new triangular face on $`uv`$.
To ensure the first triangular face is available on every edge,
when inserting $`x`$ one can temporarily keep a triangulation
by also joining it to the third vertex of its face and delete all
these auxiliary edges at the very end. Thus the graph is simple
and planar.

Each hub is incident with one edge from each opposite pair.
If at most two shares are odd, the sum of the three incident
cell counts is at most $`m/2+1`$. With three odd shares, the
triangle convention gives at most $`m/2+1/2`$. Therefore the
hub degree is at most $`3+m+2=n/2+3`$. For $`6\mid m`$ all
six counts are equal and the degree is $`3+m`$. All other
vertices have degree three.

Fix any pairing. If $`x,y`$ in a cell are paired to one another,
join them by $`xy`$ and keep two paths $`uxv,uyv`$ in reserve.
Call this a closed cell. Each remaining cell makes a binary choice.
It can send $`x`$ to $`u`$ and $`y`$ to $`v`$, leaving the path
$`uyxv`$ in reserve. Alternatively it interchanges the roles of
$`x,y`$. The two edges to the assigned hubs and the reserve path
are edge-disjoint.

This gives a routing problem on four vertices. Each hub terminal
stays where it is. Each terminal in a nonclosed cell is assigned to
its chosen hub. The unserved pairs become demands on the hubs,
where a pair assigned to a single hub needs no edges. The supply
between hubs $`u,v`$ consists of their original edge and all paths
in reserve on $`uv`$. If there are $`c_e`$ closed cells on $`e`$,
the supply on $`e`$ is $`1+m_e+c_e`$.

At any hub the supply degree exceeds the number of assigned
terminals by two plus twice the number of incident closed cells.
Discarding demands with coincident ends removes an even number of
terminals there. In particular all singleton cuts have sufficient
supply and the combined supply and demand degree is even at each
vertex. For **every** cut the difference of its supply and demand
counts is consequently even.

## 2. Choosing the assignments

There are three cuts into two hubs on each side. We will make
all three meet the cut condition, meaning that the number of supply
edges across the cut is at least the number of demands across it.

For one of these cuts let $`s`$ be the total number of cells on
the two internal edges. The supply across the cut is at least
$`m-s+4`$. Start with independent fair choices in all nonclosed
cells. A terminal on a crossing edge is equally likely to be on
either side. Its partner must belong to a different cell or be a hub.
Thus each demand involving such a terminal crosses with probability
one half. The other demands have endpoints on fixed sides.
There are at most $`m+2`$ demands in all and at most
$`(2s+4)/2=s+2`$ with both sides fixed. Counting a contribution of
one half per demand plus at most one half more for each fixed demand
bounds the expected crossing count by

```math
(m+s)/2+2\le (m-s+4)-1 ,
```

since $`s\le\lceil m/3\rceil`$ implies $`3s-m\le2`$.

**Reducing the number of random choices.** Use a graph on the
nonclosed cells, joining two whenever the pairing connects them.
Keep parallel edges. There are no loops and the maximum degree
is two. Retain independent choices, allowing their probabilities
to vary in $`[0,1]`$. Call cells with probabilities strictly between
zero and one fractional.

If four fractional cells form an independent set, the three expected
cut counts are affine functions of these four probabilities with the
others fixed. Each demand involves at most one of the four cells.
There is a nonzero direction on these four coordinates preserving all
three expectations. Move along it to the boundary of the cube.
This fixes at least one further cell. Iterate until the graph
induced by the fractional cells has independence number at most
three. The three expectations are unchanged.

**Controlling the variance.** For each of the three cuts separately,
the variance of the random demand count after this procedure is at
most $`33/8`$. To see this, group demands touching fractional
cells by component of the remaining fractional graph. Distinct
components contribute independently, since any other cells they
touch are fixed. A component's contribution always has one parity,
by fixing all choices outside it and using the parity of the total cut.

* A path on $`k`$ vertices, allowing $`k=1`$, involves at most
  $`k+1`$ demands including its two boundary demands. Alternating
  them in path order gives two classes of independent indicators,
  because no fractional cell occurs twice in either class.
  If the respective sums are $`A,B`$, then
  $`\mathrm{Var}(A+B)\le 2(\mathrm{Var}(A)+\mathrm{Var}(B))\le(k+1)/2`$.
  For $`k=2`$ use the sharper bound one. The count lies between
  zero and three with one parity, so its range has length at most
  two and its variance is at most one.
* An even cycle on $`k`$ vertices, including a double edge for
  $`k=2`$, has variance at most $`k/2`$ by the alternating argument.
  A triangle has variance at most one by parity. For each
  remaining odd cycle $`k=2a+1`$ with $`a=2,3`$, take all
  $`k`$ cyclic shifts of a set of $`a`$ pairwise nonconsecutive
  edges. The sum of indicators on each shift has variance at most
  $`a/4`$. Their total is $`a`$ times the count. By Cauchy–Schwarz
  the variance of the count is at most $`k^2/(4a)`$, giving
  $`25/8`$ for a pentagon and $`49/12`$ for a heptagon.

A component of independence number one therefore costs at most one
in variance. One of independence number two costs at most $`25/8`$,
and one of independence number three costs at most $`49/12`$.
Independence numbers add across components, giving the bound.

By parity, a failure requires demand at least two above supply, hence
at least three above its mean. A variable of variance $`V`$ exceeds
or equals its mean plus three with probability at most $`V/(V+9)`$.
Indeed, apply Markov's inequality to the square of the centred variable
plus $`V/3`$, with the shift inside the square. The sum of failure
probabilities over the three cuts is at most

```math
3\frac{33/8}{33/8+9}=\frac{33}{35}<1 .
```

So some assignment satisfies the cut condition everywhere.

## 3. Integral routing on four hubs

We include the elementary four-vertex fact needed to finish. It is a
special case of a multiflow theorem of Lomonosov
([Naves and Sebő, Theorem 19](https://hal.science/hal-00313948/document#page=16)),
and it has a [Lean proof](FORMALIZATION.md). Let
two loopless multigraphs on four vertices represent supplies and
demands. Suppose all cuts have sufficient supply and every vertex
has even combined degree. Then the demands can be met by
edge-disjoint paths in the supply graph.

Cancel a demand and supply on the same pair by using that edge
until the two supports are disjoint. The assumptions persist.
If all remaining demands have a common endpoint, the claim follows
by integral max-flow from that endpoint to a new sink, attaching
each other hub to the sink with capacity equal to its demand.
The cut conditions are exactly the necessary flow inequalities.
If the demand support is a triangle alone, its vertices can use
only supply to the fourth hub, which suffices by singleton cuts.

These exhaust the intersecting supports. If the support contains
disjoint edges and another edge, it contains a spanning path, so
all four hubs must be in one component of the supply. This also
follows by applying the cut condition to supply components.
The only three remaining possible supply edges form a tree.
The unique routes in this tree work by the cuts obtained on
deleting individual tree edges.

It remains to treat just two disjoint positive demands, say
$`q`$ copies of $`ab`$ and $`r`$ copies of $`cd`$.
Let $`A,B,C,D`$ be the respective supplies on
$`ac,bc,ad,bd`$. We send $`k`$ copies of $`ab`$ through
$`c`$ and $`q-k`$ through $`d`$. This works with the
remaining $`cd`$ routes through $`a,b`$ provided

```math
\max\{0,q-C,q-D,q-(C+D-r)/2\}
\le k\le
\min\{q,A,B,(A+B-r)/2\}.
```

Indeed the first routes then fit, and the number of available
$`cd`$ paths is

```math
\min(A-k,C-q+k)+\min(B-k,D-q+k)\ge r
```

by the displayed bounds and the cut inequalities
$`A+D,B+C\ge q+r`$.

For existence, the singleton cuts give
$`A+C,B+D\ge q`$ and $`A+B,C+D\ge r`$.
Together with the two preceding cut inequalities, these show
every lower bound is at most every upper bound.
For example, $`2(q-C)\le A+B-r`$ follows by adding the
bounds on $`A+C,B+C`$. The comparison of the two half-sums
uses $`A+B+C+D\ge2(q+r)`$. The other mixed comparisons
follow by interchanging $`a,b`$ or $`c,d`$.
The half-sums are integers by the even combined degrees at
$`c,d`$. This proves the four-vertex fact.

Apply it to the assignment from Section 2. Expand each used
supply edge into its reserved path or original hub edge and
attach each terminal's initial edge if it has one. Two terminals
assigned to a single hub just meet there. The resulting walks
are edge-disjoint, and erasing any cycles makes them paths.
Together with the closed cells this serves the entire pairing.
