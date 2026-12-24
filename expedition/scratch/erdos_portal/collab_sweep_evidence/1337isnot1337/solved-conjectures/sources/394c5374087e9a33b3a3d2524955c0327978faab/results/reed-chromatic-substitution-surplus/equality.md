# Fractional equality forces regularity and forbids claws

Written partial theorem for [#2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308), [ProofAtlas 414](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number), 14 December 2026. The [original problem](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0118%28199804%2927%3A4%3C177%3A%3AAID-JGT1%3E3.0.CO%3B2-K) asks whether every finite simple graph satisfies $2\chi\le\Delta+1+\omega+1$. This is a partial result. The first application removes the fractional equality exception in the [earlier rounding argument](FRACTIONAL-SURPLUS.md). The [nonuniform theorem](modules.md) also uses the structure of equality to color modules of very different sizes.

Write $n,\alpha,D,W$ for the order, independence number, maximum degree and clique number of a nonempty graph $G$. Put $R=(D+1+W)/2$.

**Theorem 1.** For connected $G$, equality $\chi_f(G)=R$ holds if and only if $n=\alpha R$. In that case $G$ is regular and claw-free, every maximal stable set has size $\alpha$, and the only optimal fractional coloring dual is constant $1/\alpha$.

**Theorem 2.** For each fixed finite quotient $Q$ of order $q\ge1$, every clique substitution with all sizes at least $2(q-1)(q!)^2$ and positive satisfies the exact ordinary rounded Reed bound. The ratios of the sizes may be unbounded. Furthermore, for **every** connected noncomplete $Q$ the uniform substitution $Q[H]$ satisfies the bound for all sufficiently large orders of $H$, with no hypothesis on the inner graph.

## A different supporting matrix

A stable set is an independent set. For a vector $z$ write $z(U)$ for its sum on $U$. A fractional coloring with demand $b$ assigns nonnegative weights to stable sets so that their total weight through each vertex $i$ is at least $b_i$. Write $\tau(b)$ for the minimum total cost. By finite linear programming duality it is the maximum of $y\cdot b$ over $y\ge0$ with $y(I)\le1$ for every stable set $I$.

Let $B$ be the closed-neighborhood matrix, so $(Bz)_i=z(N[i])$. Use $M=B+W\mathrm{Id}$. The diagonal term charges only a vertex's own demand. This will force the private cliques below to carry equal mass. For this fixed matrix we have

```math
2\tau(b)\le\max_i (Mb)_i\qquad(b\ge0).
```

Here are details of this version of the uniform maximum stable set argument from [Edwards and King, Lemma 4 and Section 2](https://arxiv.org/pdf/1208.5188#page=3). In any nonempty induced subgraph, take a uniformly random maximum stable set $I$. For a vertex $i$ put $m_i=|N[i]\cap I|$, always at least one. For $v\in I$, the vertices meeting $I$ in their closed neighborhood only at $v$ form a clique, including $v$. Otherwise replacing $v$ by a nonadjacent pair increases the size. If $i\notin I$ and $m_i=1$, swap its unique neighbor for $i$. Each resulting maximum stable set through $i$ has at most $W-1$ preimages by that clique property. Thus $\Pr(m_i=1)\le W\Pr(i\in I)$ and

```math
\mathbb E m_i+W\Pr(i\in I)\ge2.
```

Work on vertices with residual demand positive. Apply this distribution at unit total rate until one more vertex finishes, then repeat. There is always some positive service rate and each stage ends at a first completion, so there are at most $n$ stages and no overservice. Apply the last inequality to a vertex finishing last, active throughout. Integrating yields twice the elapsed time at most its initial row of $Mb$. This proves the bound, also trivial at zero.

Suppose now $\tau(\mathbf1)=R$ and choose **any** optimal dual $y$. Then

```math
2y=Mp,\qquad p\ge0,\qquad \sum_i p_i=1,
\qquad p_i=0\text{ if }\deg(i)\lt D.
```

Indeed, the rows of $M$ attaining the maximum at the all-ones vector are precisely those of degree $D$. If $2y$ were outside their convex hull, strict separation gives a direction $h$ with $2y\cdot h$ larger than every such row applied to $h$. At $\mathbf1+t h$ for sufficiently small positive $t$, demands stay positive and inactive rows cannot catch up. The same feasible $y$ contradicts the matrix bound. Use symmetry of $M$ to obtain the displayed form. This follows the [earlier separation argument](FRACTIONAL-EQUALITY.md) with different rows.

## The exchange argument

Let $P$ be the positive support of $p$. In $G[P]$ choose a maximum cardinality stable set $S$, breaking ties by largest $p(S)$. For $v\in S$ put

```math
C_v=\{i\in P:N[i]\cap S=\{v\}\}.
```

These are cliques of size at most $W$. Replacing $v$ by any $i$ in its clique preserves cardinality, so $p_i\le p_v$. With $m_i=|N[i]\cap S|$ we have

```math
0\ge 2y(S)-2
=\sum_{v\in S}\big(Wp_v-p(C_v)\big)
 +\sum_{i\in P:\ m_i\ge2}p_i(m_i-2)\ge0.
```

The first inequality uses dual feasibility, and the identity uses $m_i\ge1$ on $P$. Every term is nonnegative. Hence $y(S)=1$, every vertex of $P$ has $m_i\le2$, and each $C_v$ has exactly $W$ vertices all of mass $p_v>0$. **Every swap within such a clique preserves both optima.** The same conclusions apply again after recomputing the cliques.

First, $P$ has no edge to its complement. If $x$ outside $P$ has a neighbor in $P$, then $y_x>0$. While $x$ has a neighbor $v$ in $S$, swap $v$ for a nonneighbor of $x$ in $C_v$. Such a choice exists since $x$ is outside the clique and cannot extend a clique of size $W$. Each swap removes one neighbor. At the end $S$ together with $x$ is stable of dual weight greater than one. This contradiction gives $P=V(G)$ by connectivity, so $G$ is regular.

Second, any prescribed stable set $A$ can be put into $S$. Freeze the members already present. For a missing $x\in A$, if it has two neighbors in $S$, pick one of them $v$. Since $x$ is outside $C_v$, swap $v$ for a nonneighbor of $x$ as above. Now $x$ has a unique neighbor $w$ in $S$ and belongs to the new $C_w$. Swap it in. Neither removed vertex can be frozen. Continue until $A$ is included. This proves the assertion on maximal stable sets. Three independent neighbors of a vertex would give $m_i\ge3$ in the final set, excluding an induced claw.

Finally, any edge $ux$ can be realized as a single swap. Put $u$ into $S$. If $x$ has a second neighbor in $S$, remove that second neighbor by the same operation. Now $u$ can be exchanged for $x$. Both sets have dual weight one, so $y_u=y_x$. By connectivity $y$ is constant, hence $1/\alpha$ since $y(S)=1$. This proves $\chi_f=n/\alpha$ in the equality case. Conversely, the constant dual is always feasible, so $n=\alpha R$ suffices by the matrix bound. This proves Theorem 1.

## Arbitrary positive clique sizes

For positive integer sizes $k_i$ replace vertex $i$ by a clique of that size, joining two modules completely exactly across quotient edges. The fractional chromatic number of the resulting graph is $\tau_Q(k)$ by projection and uniform splitting over clique representatives. The unrounded ordinary bound is

```math
R_Q(k)=\tfrac12\left(\max_i k(N_Q[i])+\max_{K\ {\mathrm{clique}}} k(K)\right).
```

Take first a connected $Q$ containing a claw. Every positive integer substitution is connected and still contains a claw. Hence by Theorem 1 the gap $R_Q(k)-\tau_Q(k)$ is strictly positive, also for positive rational sizes by scaling. We claim

```math
R_Q(k)-\tau_Q(k)\ge\frac{\min_i k_i}{2(q!)^2}.
```

Normalize by the smallest size. On $b_i\ge1$ fix a maximizing center and a maximizing clique by their separate linear inequalities. On each such nonempty closed polyhedron, and for each vertex $y$ of the dual polytope, minimize the linear function $R_Q(b)-y\cdot b$. It is bounded below by zero by rational scaling and continuity, so the minimum is achieved at a vertex since the domain has no lines. Each vertex has rational coordinates with common denominator at most $q!$ by Cramer's rule, since all constraint entries are $0,\pm1$. This holds separately for the demand vertex and for $y$. The value there is strictly positive by rational strictness and at least $1/(2(q!)^2)$ by its denominator. Taking all choices and undoing normalization proves the claim.

The [compressed rounding bound](FRACTIONAL-SURPLUS.md) gives $\chi\le\lceil\tau_Q(k)\rceil+q-1$ by rounding up at most $q$ fractional weights. The stated threshold therefore suffices. For a connected claw-free quotient the substitution remains claw-free, since the three leaves and center of an induced claw would have to occupy four distinct modules. Apply [King and Reed, Theorem 1.6](https://arxiv.org/abs/1212.3036) directly in this case. For disconnected $Q$, apply the result to each component using the same threshold, and take the maximum. This proves the first assertion of Theorem 2.

For uniform $Q[H]$ let $n_H,k,w,d$ be the order, chromatic number, clique number and maximum degree of $H$. The chromatic number equals that for uniform clique size $k$ by using the same palettes. Write $D_Q,W_Q$ for the quotient parameters. By the [module comparison](PROOF.md), twice the true bound before rounding exceeds twice the proxy bound by

```math
D_Q(n_H-k)+(d+1-k)-W_Q(k-w)\ge0.
```

Indeed $D_Q\ge W_Q$ since some member of a maximum clique has an outside neighbor, $d+1\ge k$, and $n_H-k\ge k-w$ by pairing nonadjacent vertices. Thus the first assertion suffices when $k$ is at least the threshold. Below it, $qk$ bounds the number of colors, while the true bound is at least $D_Q n_H/2$, eventually larger uniformly for these finitely many $k$. This proves Theorem 2.

## Scope and checks

The minimum-size threshold applies even to unequal rates of growth. It settles every eventually positive-slope coordinate case in the earlier [affine argument](AFFINE-RAY-PERIODICITY.md) for the ordinary bound after deleting identically zero modules, provided all remaining slopes are positive. It does not handle a fixed small module by that argument, or give the ordinary conjecture at unit demands for general graphs.

The two tie breakers in the exchange step are essential to the proof as written. Cardinality makes each private set a clique, while the mass comparison forces reversible swaps. Positivity is used first only inside the support. No simultaneous saturation of all vertices by a chosen dual is assumed. The five-cycle has $n/\alpha=5/2=R$ and the four-vertex claw has $n/\alpha=4/3$ with $R=3$, consistent with the criterion.

See the [written review, source comparisons and scope limits](SUBSTITUTION-AUDIT.md).
