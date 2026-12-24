# Iterated two-labeled lifts contain every fixed graph

**Theorem.** For every finite simple graph $H$ there is an integer
$N(H)$ such that after $N(H)$ successive two-labeled lifts of any
nonempty graph, the final graph contains an induced $H$. There is no
restriction on the choices of the optional edges at any stage.

The lift is [Huang, Zhou and Zhou, Definition 3.3](https://arxiv.org/abs/2611.01963v1).
For each old vertex $x$ there are two vertices $z_x,b_x$. The new apex
sees all $z$ vertices and none of the $b$ vertices. For distinct $x,y$,
$z_x z_y$ and $z_x b_y$ have exactly the old adjacency of $x,y$.
An edge $b_x b_y$ is allowed only if $xy$ was an edge. The pairs
$z_x b_x$ are arbitrary.

The [application](sparse-reduction.md) removes wonderfulness as a
separate hypothesis in a reduction toward
[the Erdős–Hajnal conjecture](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture).
The [one-step obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/75b1d146b1b2dfe5df7268eeb2aee0e7d6af479e/research/erdos-hajnal/limits-of-lifts.md) explains the need to
go beyond a single lift. That count does not by itself imply this theorem.

## Following vertices in a fixed infinite sequence

Fix an infinite sequence of successive lifts, including all its edge
choices. Track a finite tuple of distinct current vertices. In one step
we can replace each by its $z$ or $b$ child, independently. We may also
take the new apex as another tracked vertex. We can forget any vertices.
In particular, descendants of distinct tracked vertices stay distinct.
A nonedge between tracked vertices stays a nonedge. An edge can be
lost only on a step where both endpoints take $b$ children.

Call a present edge **red** if it survives every possible finite sequence
of descendant choices for its endpoints. Call the other present edges
**blue**. The colors refer to the fixed future sequence of lifts.
No effectiveness in deciding a color is required. Red is permanent.

**Stabilization.** For the present tuple, among all future tuples of
descendants that preserve every present edge, choose one maximizing
the number of red edges. There is such a tuple because the present one
is admissible and the quantity is integer-valued and bounded. Now each
blue edge stays blue under **every** further choice of descendants
as long as it survives, even if some other edges are lost.

To prove this, suppose a surviving blue edge $xy$ could turn red.
Replay just those choices of descendants of $x,y$ from the maximizing
tuple, using $z$ at every step for every other tracked vertex.
Since the sequence of lifts is fixed, these two vertices have exactly
the same descendants and the same future. No other edge can have
been lost. This strictly increases the red count, a contradiction.

Consequently, on a stabilized tuple we can erase a single designated
blue edge. Follow choices witnessing its loss, sending all other
vertices along $z$ children. No other pair changes adjacency or color.
This also works after earlier erasures. It works in the presence of
new tracked vertices if those vertices are sent along $z$ children.
Whenever we add vertices we can stabilize the enlarged tuple while
preserving all its present edges. The colors of surviving old pairs
are unaffected by this later stabilization.

## A finite game

The preceding observations let us implement the following process from
an empty tracked set. At a move we specify a subset $S$ of the current
vertices.

1. Erase all blue edges within $S$.
2. Add one vertex with nonneighbors exactly $S$ among the old vertices.
   Its incident edges receive arbitrary red or blue colors.

Indeed erase the indicated edges one at a time, then take $b$ children
on $S$, $z$ elsewhere, and retain the new apex. No blue edge remains
within $S$, so none of the remaining edges is lost. Stabilize again
and read the new colors. This realizes precisely the process. All
implementations of individual moves use finitely many levels.

We prove that, for any fixed nonempty $H$ and any $k\ge1$, there is a
finite strategy ensuring either an induced $H$ with all its edges red,
or a clique of order $k$ with all its edges blue. A red induced copy
requires actual nonedges at every nonedge of $H$.

**Auxiliary observation about vertex colors.** Suppose a finite strategy
ensures either of these two outcomes. For every fixed $r\ge 1$ one can
ensure an outcome all of whose vertices also have the same auxiliary
color, even if an adversary colors each vertex from $r$ colors at its
arrival.

Induct on $r$. For $r=1$ use the given strategy. For larger $r$ simulate
the given strategy on vertices of color one. To supply its next vertex
with requested subset $S_1$, start a fresh game on the other colors,
using the inductive strategy for $r-1$. At each attempt request the
union of $S_1$ and the subset requested in that fresh game. If a vertex
of color one arrives, keep it in the first simulation, abandon that
fresh game, and advance the first simulation by one move. Otherwise
the vertex advances the fresh game, which must win in boundedly many
attempts unless interrupted. Edges between the simulations are irrelevant.
On previously accepted vertices of color one the only change during
these attempts is erasing the blue edges in the fixed set $S_1$.
Repeating this erasure has the same effect as doing it once. Thus each
simulated move is valid. The product of the two move bounds suffices.

**Strategy.** Induct on $k$. A single vertex works for $k=1$.
For $k>1$, build an all-red induced copy of $H$ in a fixed vertex order.
Suppose we have built a red induced copy of the current prefix. Let
$X$ be the required neighbors of the next vertex in this prefix, and
$Y$ its remaining vertices. On each attempt include exactly $Y$ from
the prefix in the requested set. No edge of the prefix is ever lost.

If all edges to $X$ arrive red, accept the vertex and continue, forgetting
any failed attempts at this stage. This always works if $X$ is empty.
Otherwise, color each failed attempt by a vertex of $X$ to which it
has a blue edge. This edge persists throughout the stage because no
vertex of $X$ is in any requested set. On the failed attempts themselves,
use the inductive strategy for $k-1$ with the auxiliary observation
for $|X|$ colors. More explicitly, on every attempt add to $Y$ the
subset of past failures requested by this strategy, before seeing
the new colors. If the attempt fails it is a valid next move of this
simulation. Unless the prefix grows, we obtain either a red induced
$H$ or a blue clique of order $k-1$ with one common auxiliary color.
In the latter case its common blue neighbor in $X$ gives a blue clique
of order $k$. Each stage is bounded, and there are at most $|H|$ stages.
This proves the strategy claim.

## From the game to a uniform finite bound

Play with $k=|H|$. On a blue clique erase exactly the pairs prescribed
by the nonedges of $H$. Thus either outcome gives an induced $H$ at
some finite level of our fixed infinite sequence.

An induced graph persists in all subsequent levels by choosing just
$z$ children. It suffices to consider sequences starting at a single
vertex, since restriction to the two children of each retained index
and the new apex is again a lift. If arbitrarily long sequences from
one vertex avoided $H$, their finite prefixes would form an infinite
finitely branching tree. Each finite graph has only finitely many
choices of the next lift with the indicated labels. König's infinity
lemma would give an infinite sequence avoiding $H$, contrary to the
game argument. This proves the theorem.

**Scope.** This proof is qualitative. The move bound in the finite game
does not bound how far one might need to follow descendants to stabilize
or erase an edge. Compactness is used only after proving the assertion
for every infinite sequence. There is no claim that the Erdős–Hajnal
property is preserved by taking lifts.
