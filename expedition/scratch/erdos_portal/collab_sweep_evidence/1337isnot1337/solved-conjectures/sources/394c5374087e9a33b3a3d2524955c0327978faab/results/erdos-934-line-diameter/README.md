# Erdős’s edge-distance problem

**Partial result on [Erdős problem 934](https://www.erdosproblems.com/934).** The normalized extremal edge count has a limit. The limit equals the supremum over finite examples. For every fixed diameter we obtain a strict saving in the general upper coefficient $`3/2`$. Determining the sharp coefficient for diameter three or higher remains open.

Let $`m_t(d)`$ be the largest number of edges of a finite simple graph of maximum degree at most $`d`$ whose line graph has diameter at most $`t`$. In the notation of [Cambie et al.](https://arxiv.org/abs/2103.11898v2), $`h_t(d)=m_t(d)+1`$. In the more general version, $`M_t(d)`$ is the largest number of edges that can be marked so that their pairwise line graph distances, measured in the ambient graph, are at most $`t`$. Equivalently it is the maximum clique number of $`L(G)^t`$ under the degree constraint.

## Results

For fixed $`t=k+1\ge2`$, both $`f=m_t`$ and $`f=M_t`$ satisfy

```math
\lim_{d\to\infty}\frac{f(d)}{d^t}
=\sup_{b\ge1}\frac{f(b)}{b^t}.
```

The two suprema need not be identified with one another. The [product proof](LIMIT.md) transfers any one finite example to every sufficiently large degree with arbitrarily small relative loss. Thus, at any given $`t\ge4`$, a single finite graph with $`m_t(d)\gt d^t`$ would already refute the corresponding asymptotic upper conjecture.

For every positive integer $`d`$, the [random walk proof](GAP.md) and [marked-edge extension](MARKED.md) give, respectively,

```math
m_t(d)\le \frac{3d^t}{2(1+4^{-k}/400)},\qquad
M_t(d)\le \frac{3d^t}{2\left(1+4^{-k}/(400(1+100k))\right)}.
```

These improve the leading coefficient in Theorems 6 and 8 of Cambie et al. for fixed $`t\ge3`$. Their bounds with lower-order terms can be stronger for small degrees. The new estimates are not sharp at diameter two. At diameter three the whole-graph result gives

```math
\frac{253}{225}\le \lim_{d\to\infty}\frac{h_3(d)}{d^3}\le\frac{9600}{6401}.
```

The lower bound is due to [Kumar, Mohar and Pragada](https://arxiv.org/abs/2607.02698). Their Problem 1.12 asks for an eventual exact upper bound on $`h_3`$. For $`t\ge4`$ the conjectured whole-graph coefficient is one.

## Line diameter at least four

For **distance-regular graphs** there is a strict finite bound. If $`t\ge4`$, a connected distance-regular graph of degree $`d\ge3`$ and line graph diameter at most $t$ satisfies

```math
|E(G)|\lt(d-1)d^{t-1}.
```

The [proof](POWER.md) uses spectral projections and counts of closed walks. The [exact computation](check_power.py) treats the remaining intersection arrays, including a rational interval argument uniform over large degrees.

For fixed $`t\ge4`$ and girth at least $`2t`$, the [walk theorem](WALKS.md) gives the upper coefficient one even for irregular graphs. It also treats graphs with few repeated walks, with an extra condition on adjacent endpoints when $t$ is even. In the [regular high-girth case](RADIAL.md) all sufficiently large degrees force bipartiteness and the exact tree count. See the [walk](check_walks.py) and [layer](check_radial.py) checks.

## Line diameter three

* The [distance-regular classification](REGULAR-THREE.md) leaves just the odd graph $`O_4`$ and the truncated Witt graph above the projective-plane edge count for degree at least three. The [finite calculation](check_regular_three.py) forms part of the proof. Among [connected regular graphs with at most four adjacency eigenvalues](FOUR-EIGENVALUES.md) and degree at least three, only the truncated Witt graph reaches $`(337/300)d^3`$.
* For [regular graphs of girth at least six](GIRTH-SIX.md) and degree at least three, the only possibilities are projective-plane incidence graphs and the odd graph $`O_4`$. The proof uses the structure of the last distance layer. See the [example checks](check_girth_six.py).
* Any graph mapping locally surjectively to the [truncated Witt graph](WITT.md) has at most $`(253/225)d^3`$ edges. This bound allows equality. Problem 1.12 would require eventual **strict** inequality with room for the extra unit in $`h_3`$. See the [fiber checks](check_witt.py).
* [Exact lifts](EXACT.md) preserve the ratio at seed degree one more than a prime power. Degree 15 falls outside this construction. A [projection obstruction](PROJECTIONS.md) limits extensions using several affine directions. See the [lift](check_exact.py) and [projection](check_projections.py) checks.
* With [few repeated two-step walks](STABILITY-THREE.md), the upper coefficient falls to one and graphs near this bound have a large nearly bipartite subgraph.

## Evidence

- [Sources, scope, prior-work search and audit](SOURCES.md)
- [Product and truncated Witt graph checks](check.py)
- [Exact walk and moment identities](check_gap.py)
- [Marked-edge counts](check_marked.py)
- [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1357)

The two distance-regular proofs use exact finite computations. The other checks illustrate the arguments and test identities. No Lean formalization, independent review or external refereeing is claimed.
