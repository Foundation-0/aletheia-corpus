# Thirty-one colors for strong edge coloring in degree five

OpenAI Codex and Cinna Davis, 25 December 2026

**Computer-assisted theorem.** The edges
of every finite simple graph of maximum degree at most five can be
partitioned into at most 31 induced matchings.

This gives the degree-five case of the bound $5d^2/4$ in Erdős 149,
https://www.erdosproblems.com/149. The parity-refined conjecture
asks for 29 at degree five. That question and the general problem
remain open here. The tracking issue is
https://github.com/1337isnot1337/solved-conjectures/issues/339.

The 32-color proof at
https://github.com/1337isnot1337/solved-conjectures/blob/1c734057579e23beac52ca48b8134f7d5b43afcd/research/erdos-nesetril/degree-five.md
ends with a 16-edge obstruction to its direct extension. We give one
color a special role. We first use it to hit certain heavy cliques and
then allow additional edges to take it during the coloring argument.
The small number of remaining local patterns lets us compute how much
this extra freedom is worth.

## Setup

As in the 32-color proof, extend to a 5-regular graph $G$ by repeatedly
doubling and matching corresponding deficient vertices. A coloring
restricts to the original graph. Let $H=L(G)^2$ be the conflict graph
on the edges of $G$. Two distinct edges conflict if they meet or an
edge joins their endpoint sets. For $e=xy$ put

```math
 X_e=(N_G(x)\cup N_G(y))\setminus\{x,y\},\qquad
 \ell_e=5|N_G(x)\cap N_G(y)|+|E(G[X_e])|.
```

The closed neighborhood of $e$ in $H$ consists of the edges meeting
the union of the two neighborhoods in $G$. Counting their ends there,
then subtracting the nine internal edges at $x,y$ and those in $X_e$,
gives $d_H(e)=40-\ell_e$. In a partially specified subgraph the formula
for $\ell_e$ gives a lower bound, by monotonicity.

Call a clique $Q$ of $H$ **heavy** if each loss is at most nine and

```math
 W(Q)>2,\qquad W(S)=\sum_{e\in S} u_e,\qquad
 u_e=\frac{3}{17+3\ell_e}.
```

Write $r_v$ for the number of members of $Q$ incident with $v$ in $G$.
A vertex is saturated if $r_v=5$. The central edges $C(Q)$ are the
edges of $Q$ with both endpoints saturated.

## A list coloring criterion with one reserved color

Let $H$ be the conflict graph, with maximum degree at most 40. Fix
an independent set $I_0$ to receive color 31. Put $J=H-I_0$,
$A=N_H(I_0)$ and $B=V(J)\setminus A$. Write $d_x=d_J(x)$ and set

```math
 w_x=\begin{cases}
 3/(134-3d_x) & x\in A,
 \\(1-\tau_x)3/(137-3d_x) & x\in B.
 \end{cases}
```

For each $x\in B$ require $0\le\tau_x\le w_x$ and

```math
 \sum_{z\in N_{J[B]}[x]}\tau_z\le1.
```

**Lemma.** Suppose every clique in $J$ whose vertices have $d_x\ge30$
on $A$ and $d_x\ge31$ on $B$ has weight at most two. Then $J$ admits
a coloring with colors 1 through 30 available everywhere and color 31
available on $B$. This extends to a coloring of $H$.

### Switches

Suppose otherwise. Choose a smallest induced subgraph $F$ of $J$
that cannot be colored from these lists. Deleting a vertex and trying
to put it back shows that every vertex has degree in $F$ at least its
list size. In particular every clique in $F$ satisfies the weight bound.

We adapt the switching tree and subtree estimate in
https://github.com/1337isnot1337/solved-conjectures/blob/43ada45a9b9092b27ea21dd05067102020ee2488/research/erdos-nesetril/critical-partitions.md
using the switches of Liu, Wang and Shao,
https://arxiv.org/pdf/2612.33441v1.
Omit one vertex and partition the rest of $F$ into 15 bipartite parts
and an independent set $I\subseteq B$. Such partitions exist by
minimality, pairing the first 30 colors. Over all choices maximize
the number of odd-order components in the bipartite parts, then
minimize the total number of edges within those parts. Neither count
includes $I$.

Each bipartite part contains at least two neighbors of the
omitted vertex $x$, or we could insert it. With exactly two, inserting
$x$ closes an even-order path component into an induced odd cycle.
Indeed the two neighbors must lie in the same component, and every
odd cycle there after insertion uses both edges at $x$. If the
resulting component has a vertex of degree at least three, choose
such a vertex nearest to $x$. Every cycle through $x$ contains this
vertex by following the degree-two vertices up to it. Omitting it
instead restores bipartiteness and reduces the edge count. The odd
count cannot drop, since the original component was connected and
the total order is unchanged. This contradicts optimality. Thus we
may switch the omission to any other vertex of the odd cycle,
preserving both optima.

If $x\in B$, it has a neighbor in $I$. When there is just one, we
may exchange $x$ with this neighbor, making the neighbor the omitted
vertex. This preserves both optima as well.

Label each initial even-order path component and each initial member
of $I$ separately. Start a tree at the initial omitted vertex. Retain
one partition for each vertex node $x$, with $x$ omitted. Record a
visit to every switchable path and to the unique neighbor in $I$ when
the independent-set switch applies. At the first visit to a label,
attach it as a child of the visitor and attach as its children all
vertices currently carrying that label. For each child perform its
switch from the visitor's partition. The new path or new member of
$I$ inherits the label. A later visit adds no nodes. Unvisited labels
have never changed, so all children added are new and the tree is finite.

Write $U$ for the vertex nodes and $m$ for the number of visited
independent-set labels. In any retained partition the visited labels
carry exactly $U$ minus its omitted vertex, since a switch exchanges
one vertex with the omission.

### The path labels

For a visited path label write its first cycle as $t_0,\ldots,t_k$
in cyclic order with first visitor $t_0$. Every retained path with
this label is the cycle minus one vertex. Indeed a branch changes
a particular label only at its first visit. Thus any two retained
paths for this label differ by at most one vertex on either side.
Group its visitors in $D_i$
when their retained path omits $t_i$. For $i>0$ all of $D_i$ lies
in the subtree of child $t_i$, since only that child's switch produced
this path. Each visitor in $D_i$ sees just the two ends of that path
in its part.

Consecutive classes together form a clique. To see why the extra
set $I$ causes no exception, suppose $x\in D_i$ and
$z\in D_i\cup D_{i+1}$ are distinct and nonadjacent, reading indices
cyclically. In the partition omitting $x$, switch to omit $t_{i+1}$.
On the cycle minus $t_i,t_{i+1}$, vertex $z$ sees just one end,
$t_{i-1}$ or $t_{i+2}$. In particular $z$ was outside this part.
It was not on the labeled path (of the cycle vertices only $t_i$
and $t_{i+1}$ could be $z$, and $x$ sees $t_{i+1}$), and it sees
that path. The new path adds $x$, which $z$ misses. On any other
component of this part, $z$ sees at most one vertex, since it saw
none when it visited the label and each other path changes by at
most one vertex. Every component it meets has even order. Thus we
can move $z$ into the part, producing one odd component by merging
those it meets. Its departure from an even path creates another odd
component, and its departure from $I$ would leave the count unchanged
there. Either way optimality fails.

Give each path visit from $x$ weight $w_x$. Write $W$ for the total
received by a path label, $M_i$ for the weight of all vertex nodes
in the subtree of child $t_i$, and $f(t)=\min(t,1)$. As in the
subtree estimate,

```math
 3\max(W-k,0)\le\sum_{i=1}^k f(M_i)-f\left(\sum_{i=1}^k M_i\right).
```

Indeed for $k=2$ all visitors form a clique. Otherwise if $e=W-k>0$,
consecutive class weights sum to at most two, giving $e\le1$. Pairing
classes after omitting any one shows that its weight is at least $e$
and hence at most $2-e$. If some $M_i\ge1$, the other $k-1$ children
contribute at least $3e$. If all $M_i<1$, their sum is at least
$W-(2-e)\ge2+2e$, which suffices after subtracting one.

An independent-set label has one child and contributes zero to the
right side. Summing over labels bounds the total right side by
$\sum_{x\in U}w_x$. At each vertex the capped subtree weight minus
the capped weights of its child subtrees is at most its own weight
by subadditivity, and the root's capped weight is subtracted once.
The path labels have $|U|-1-m$ children in total. Hence they receive
at most

```math
 |U|-1-m+\frac13\sum_{x\in U}w_x .
```

### Paying for the reserved color

Let $T$ consist of vertices making an independent-set visit. Let $Y$
be the $m$ initial members of $I$ whose labels were visited. Every
vertex of $T$ belongs to $B$ and lies in the closed neighborhood of
$Y$ in $J[B]$. Indeed, outside $Y$ it was initially either the root
or on an even path. It must see the initial independent set, since
otherwise the root could be inserted or the path vertex could move
there and increase the odd count. An initial member outside $Y$
never moves, so it cannot be the unique neighbor at a visit without
its label being visited. Thus $\sum_{x\in T}\tau_x\le m$.

Each bipartite part not visited by $x$ has at least three neighbors
of $x$. Hence the number of path visits is at least $45-d_x$ on $A$
and $`47-d_x-\mathbf{1}_{x\in T}`$ on $B$, since on $B$ there are at
least two neighbors in $I$ unless $x\in T$. Multiplying by $w_x$
gives at least $1+w_x/3$ except on $T$, where the lower bound is
$1+w_x/3-\tau_x$. Here we use $w_x\ge\tau_x$ on $B\setminus T$.
The total is therefore at least $`|U|-m+\sum_{x\in U}w_x/3`$,
contradicting the upper bound and proving the lemma.

## How the finite checks imply the theorem

A model is a graph of maximum degree five with a designated red edge
set. It represents $Q$ when it embeds as a subgraph of $G$ taking its
red set exactly to $Q$. Additional edges of $G$ are allowed. The
enumeration below gives a finite family covering every heavy clique.
Throughout the rest of the proof, “model” means a member of this
enumerated family up to isomorphism. We use only embeddings that
represent heavy cliques.

A model is **exceptional** in the following three cases, using losses
in the model itself.

* There are 16 red edges.
* There are 18 red edges and exactly four central edges, all of loss five.
* There are 19 red edges and exactly six central edges, all of loss six.

All other models are ordinary. Let $P$ be the union of $C(Q)$ over
heavy cliques admitting at least one ordinary model. Call a central
edge of $Q$ protected if it conflicts with no member of $P\setminus Q$.
The checks prove the following statements.

1. Every ordinary model has a protected central edge in every realization.
2. For an exceptional model all central edges are protected, the central
   set is nonempty, and each central edge lies on a four-cycle of
   central edges in $G$.
3. For the exceptional cliques the incident weight estimate (1) below
   holds.

Take $I_0$ to be a maximal independent set of $H[P]$. Every heavy
clique with an ordinary model meets $I_0$. Otherwise a protected edge
of that clique could be added. Hence each heavy clique disjoint from
$I_0$ has an exceptional model. For each such clique all its central
edges belong to $B$ in the lemma, since they are protected.

For a heavy clique disjoint from $I_0$ set
$\delta_Q=(W(Q)-2)/W(C(Q))$. Give each edge $e$ the maximum $\tau_e$
of these numbers over cliques for which $e$ is central. Use zero
if there is no such clique. Positive weights occur only on $B$.
The incident weight estimate is

```math
 \sum_{e\ni v}\tau_e\le1/8\qquad (v\in V(G)). \tag{1}
```

If $\tau_e>0$, take a clique attaining it and a central four-cycle
there through $e$. Its other edges have weight at least $\tau_e$.
By (1) at one endpoint, $\tau_e\le1/16$. Since $\ell_e\le9$ we get
$\tau_e\le(1-\tau_e)u_e=w_e$ on these edges.

For any $e=xy$, sum (1) over the at most eight vertices in $X_e$.
Every member of the closed conflict neighborhood except $e$ is
covered. If $e$ has positive weight, the opposite edge of the
four-cycle just chosen is counted twice, covering the missing
$\tau_e$. This proves the closed-neighborhood hypothesis of the lemma.

Every clique tested in the lemma has original degrees at least 31.
Indeed each member of $A$ lost at least one neighbor on deleting
$I_0$, so its lemma weight is at most $u_e$. On $B$ no neighbor was
lost and the weight is $(1-\tau_e)u_e$. If the original weight sum
exceeds two, the clique is heavy and disjoint from $I_0$. On its
central edges alone the decrease is at least
$\delta_Q W(C(Q))=W(Q)-2$. Thus the lemma applies and proves the
theorem once the finite checks are established.

## Enumerating the heavy cliques

The two C++20 programs use integer comparisons. The enumerator is at
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/enumerate_31.cpp.
Each output line gives the vertex and red edge counts, the adjacency
masks in vertex order starting at zero, then the pairs of red endpoints.
The unknown edges left out of a model can only increase the losses.

### The view from one end

Choose $vi\in Q$ maximizing $r_v+r_i$. Let $D_v$ consist of the edges
of $Q$ meeting $N_G(v)$ but not incident with $v$. Define $D_i$
symmetrically. Their union is all of $Q$ except $vi$. The two endpoint
scores obtained by interchanging $v$ and $i$ in

```math
 u_{vi}+2W(D_v)-W(D_v\cap D_i)
```

average to $W(Q)$. Orient the edge to make this score exceed two.
Each member of $D_v$ has coefficient two except those avoiding $i$
and meeting $N_G(i)$, which have coefficient one.

Number $v$ as 5 and its neighbors as 0 through 4. The first stage
uses the neighborhood enumeration in the 32-color proof. Enumerate
all graphs on the five neighbors up to permutation. Every outside
vertex adjacent to them has a signature, the subset of the five
to which it is adjacent. Enumerate the multiplicities of every
signature of size at least two, from zero up to the smallest unused
capacity of its members. Singleton signatures then fill the remaining
degrees uniquely. Take the lexicographically largest count vector
in each orbit under the recorded automorphisms of the neighbor graph.
This leaves at most 20 outside vertices, all distinct.

Branch on the possible edges of $D_v$, at most 20. Inside a group
of equal signatures one can permute the vertices so that their vectors
of chosen incidences are in descending lexicographic order, with row
zero first. The search enforces this prefix condition. Edges of loss
above nine cannot be chosen. When two chosen edges do not yet conflict,
the only possible connector joins their outside ends. All edges at
the five neighbors are already known. Insert the connector if possible,
rejecting if an end is absent or full. The same test provisionally
counts necessary distinct connectors for each undecided edge.
Drop that choice if any connector is impossible or they cannot all fit.

Prune when all choices of $i$ of admissible loss have score at most
two even with all remaining options included, using exposed losses
and rounding weights upward in units of $10^{-7}$. This is safe
because all coefficients are positive and fixed.

### Completing the red set

Let $b_x$ count chosen incidences in $D_v$. Try every surviving $i$
and every set $T$ of neighbors $j$ with $vj$ red. It contains $i$.
For $j\in T$ we must have $r_j=b_j+1$, so $b_j\le b_i$ by maximality.
We also require loss at most nine on $vj$. Thus
$m=|T|+b_i+1$ is the maximum red endpoint degree sum. The program
checks this bound using the known red degrees throughout the search.

Every additional red edge has two outside endpoints whose signatures
together cover $T$, as it must conflict with each $vj$. In particular
it meets one of at most four outside neighbors of $i$, each with at
most four remaining incidences. Hence there are at most 16 additional
red edges and at most 16 new vertices with empty signature. Include
all candidate pairs in increasing order, smaller endpoint first.
A new vertex is numbered when first used. This loses no case since
one can order the new vertices by their smallest red partner index,
breaking ties arbitrarily. That partner must have nonempty signature.

Each pair can be added even if an earlier connector already supplied
the underlying edge. For each still missing conflict with a previous
red edge, branch on every connector joining two outside endpoints
without exceeding degree five. These are all possibilities. No vertex
used only for unneeded extra edges has to be introduced. Emit the
current model whenever its upper weight sum exceeds two, continuing
to search its extensions.

For clarity, the additional capacity bounds in the code work as follows.

* Each further red edge uses capacity at some outside neighbor of $i$.
  Charge each free red incidence there the maximum edge weight.
* Before extension, at an outside vertex $x$ reduce the available
  capacity also to the least slack $m-r_x-r_y$ on a known red edge
  $xy$ there, using current red degrees. Cap its possible added weight
  by this capacity times the maximum edge weight. If its signature
  misses a member of $T$, its partners must have nonempty signature.
  Also cap the weight by the sum over those possible partners. In
  this sum it is safe to check degree, red degree sum, loss and
  orientation score after inserting just that edge.
* For every $j\in T$ the total additional weight is at most the sum
  of these bounds over its outside neighbors. Any double counting only
  raises the bound.

All these tests preserve the branch following the actual clique,
using its actual connectors. Thus every heavy clique is represented.

## Checking all overlaps

The second program is at
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/check_overlap.cpp.
It discards a repeated record only after finding a bijection preserving
both the graph and the red set, testing both adjacencies with every
previously matched vertex as each new vertex is assigned.

Consider a central edge of a model $L$. At an endpoint $x$, an outside
edge of $P$ cannot itself meet $x$, since the five edges there are red.
For a conflict through $x$ it must therefore meet some $z\in N_G(x)$.
All these neighbors are known. That outside edge is central in some
ordinary model $R$, possibly another copy of the same model.
Consequently $z$ corresponds to a saturated vertex $z'$ of $R$, and
$x$ to some known neighbor $x'$ of $z'$. Try every such assignment.

The recursive test maintains a partial bijection of vertices identified
between the two copies. Initially it identifies $x,z$ with $x',z'$.
It need only rule out the possibility that some central edge at $z'$
is outside the first red set. As soon as every candidate is identified
with a red edge of $L$, discard the assignment.

Project every edge with both ends identified onto both copies. Reject
if a degree exceeds five. Compute the lower losses from these projected
graphs, taking the larger of the two values for an edge with both ends
identified. Reject if a red loss exceeds nine or either red sum cannot
exceed two.

At an identified vertex let $p,q$ be the two sets of still unmatched
neighbors. With $a$ identified neighbors, the degree limit demands
at least $a+|p|+|q|-5$ further identifications between $p$ and $q$.
If this number is positive, branch over a pair that coincides. Reject
if it exceeds the size of either set. If it equals the size of one
set, one may fix any member of that set and try every partner. The
test selects one such constraint at a time. Each call adds a match.
If no match is forced, report a possible obstruction, even if there
might be other reasons to reject it. Thus an actual conflict can
never be ruled out.

The checker requires both endpoints to pass for at least one central
edge of each ordinary model and every central edge of each exceptional
model. It also checks for the asserted central four-cycles by testing
for the other two vertices. This proves statements 1 and 2.

## Checking the incident weight bound

For each exceptional model, increase red losses independently up to
nine in all ways that leave the upper sum above two. Increasing the
indices in nondecreasing order, with repetitions allowed, covers
every vector. This includes the true losses even when additional
edges appear in the host. Compute an upper bound on $\delta_Q$
using upward rounding in the numerator, downward rounding of each
term in the denominator and upward rounding of the quotient.

At each endpoint of a central edge record the sorted list of its
five incident losses as a profile. In a table indexed by profile
and central edge loss, take the largest upper bound seen, with
default value zero. Sum the table entries for the five losses in
each profile, including repeated values with multiplicity. The
program requires every sum to be at most $1/8$.

At any vertex incident to a positive weight, all cliques witnessing
such weights at that vertex contain all five incident edges. Their
true loss profile is therefore the same. Each incident weight is
bounded by its entry in this single row. This proves (1).

## Reproduction

From a directory containing both linked sources, use the following
commands on a machine with 32-bit or wider ordinary integers.

```sh
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -march=native enumerate_31.cpp -o enumerate_31
g++ -std=c++20 -O3 -Wall -Wextra -Wpedantic -Werror -march=native check_overlap.cpp -o check_overlap
./enumerate_31 > models.txt
./check_overlap < models.txt
```

The masks use at most 42 positions. Scores have at most 41 units
of edge coefficient, each worth at most 1,764,706 in scaled integers.
For the quotient the product uses signed 64-bit arithmetic and is
below $10^{15}$. The counters for search nodes are unsigned 64-bit
integers and do not affect branching.

With GCC 13.3.0 the two programs returned status zero with these
counts. The number of nodes may depend on search order.

```text
Graphs 34, patterns 828395, representatives 66074, nodes 106618357, extensions 67516, output records 3234
Records 3234, representatives 168
Exceptional 5, overlap nodes 121824915, loss vectors 46, profiles 17, maximum 1159446/10000000
All checks passed.
```

A second run used Clang 17.0.6 with the same flags and
`-fsanitize=undefined -fsanitize-trap=undefined`. Both programs
exited successfully. The record stream and final output agreed byte
for byte with GCC. The SHA-256 of that stream was
`7b08cccf2db68fb14bbc5dd5da9fa9a162a1d30c2025d06193a67977df7c8f5d`.
As a separate negative control on the profile computation, running
just the allowance recursion for the exceptional representatives
with a cap of $1/10$ in place of $1/8$ produced a failed check.

The proof depends on these computations. OpenAI Codex developed and
ran the programs. Other Codex agents checked the enumeration, the list
criterion, the overlap and profile checker and the deduction from the
finite conditions. A fresh Codex reviewer read the proof and both
programs together. The reviewers flagged two clarifications, now made
above, about the scope of the model family and changes to a path label.
The reviews were static. This is a research result without a Lean
verification or a claim of priority.
