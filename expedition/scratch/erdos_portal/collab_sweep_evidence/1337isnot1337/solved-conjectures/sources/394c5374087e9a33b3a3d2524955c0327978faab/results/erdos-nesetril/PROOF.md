# Strong edge colorings from clique weights and degree reductions

[Issue 339](https://github.com/1337isnot1337/solved-conjectures/issues/339#issuecomment-7717287683) · [ProofAtlas importance rank 494](https://www.proofatlas.ai/open-problems/#problem-erdos-nesetril-strong-edge-coloring-conjecture) · [Earlier fractional argument](https://github.com/1337isnot1337/solved-conjectures/blob/7ff0b71fdff76603051851ef1cab0ef0fa7549ba/research/erdos-nesetril/README.md)

**Partial result, 14 December 2026.** The size bounds use a recent preprint as a theorem input. The extensions by one, two and three degrees are independent of that input. The [audit](AUDIT.md) records the internal review and the finite checks. The preprint’s computer certificates have not been independently verified here.

The target is [Cranston, Conjecture 28, p. 20](https://arxiv.org/pdf/2210.05915#page=20), including the odd-degree correction to the [Erdős #149](https://www.erdosproblems.com/149) bound. For a finite simple graph $G$ of maximum degree $\Delta$, put

```math
K=\Delta^2+\lfloor\Delta/2\rfloor^2,\qquad H=L(G)^2.
```

We seek $\chi(H)\le K$. An independent set of sites in $H$ is an induced matching of the **original** host. Below, deleting sites always takes induced subgraphs of $H$. In particular, an edge whose site has been removed still acts as a connector.

## The resulting bounds

For a component containing an edge let a positive integer $D$ bound all adjacent degree sums there. Use the same $\Delta$ and palette across components. Write

```math
C=5D^2/8,\qquad R=\lfloor 2K+2-C\rfloor .
```

**Theorem.** If $R\ge0$, the component admits a strong $K$-edge-coloring whenever it has at most $2K+R$ edges. More generally it suffices that every induced subgraph of its conflict graph that is minimal with chromatic number greater than $K$ has at most $2K+R$ sites. The empty graph needs no colors.

* For even $\Delta$, take $D=2\Delta$. This gives the exact target through $5\Delta^2/2+2$ edges per component, in particular for graphs on at most $5\Delta$ vertices per component. It also suffices that deleting **one induced matching** leaves no induced matching of size three among the remaining sites, regardless of the original edge count.
* For odd $\Delta$ with no adjacent vertices both of degree $\Delta$, take $D=2\Delta-1$. Then $R=\lfloor 3\Delta/2+15/8\rfloor$. This gives the parity-correct target under the displayed size condition.
* For unrestricted odd $\Delta$, replacing $K$ by $k=\lfloor5\Delta^2/4\rfloor$ and taking $D=2\Delta$ gives $C=2k+1/2$. This gives $k$ colors through $2k+1$ edges. It loses $(\Delta-1)/2$ colors compared with the target.

The component size cutoffs can also be applied after repeatedly discarding sites of current conflict degree below the palette size. Reinsert in reverse order and choose a color missed by the already colored neighbors. Thus the bounds apply to arbitrarily large hosts with small remaining conflict components.

## Input and notation

Use [Peng and Wu, *The Erdős–Nešetřil conjecture for large Ore-degree*, version dated 13 December 2026, Section 2.1, Theorem 4](https://zenodo.org/records/25143307/files/main.pdf#page=5). Their $n=D/2$, and their closed conflict degree is $d_H(e)+1$. For **every** positive degree-sum bound $D$, each denominator is positive and every nonempty clique $Q$ of $H$ satisfies

```math
\sum_{e\in Q}\frac{1}{C-1-d_H(e)}\le1.
```

The theorem states that equality requires all edges of a component formed from a five-cycle with five equal independent parts of size $D/4$ and complete consecutive links. The large-degree hypothesis on their coloring theorem does not enter this inequality. For the degree check, the closed conflict neighborhood of $uv$ comprises exactly the edges meeting $N_G(u)\cup N_G(v)$, as in the [earlier note](https://github.com/1337isnot1337/solved-conjectures/blob/7ff0b71fdff76603051851ef1cab0ef0fa7549ba/research/erdos-nesetril/README.md). Summing the degrees over each neighborhood separately gives at most $d_G(u)(D-d_G(u))+d_G(v)(D-d_G(v))\le D^2/2$.

Take $D$ integral. An equality component has $C/2$ edges. With an integer budget $k$ and $2k+2\ge C$, there is one important endpoint exception. If $C=2k+2$, an equality component itself needs $k+1$ colors. We first set aside equality components that fit the budget. For the three applications above they always fit. In the theorem with $k=K$, one can always lower $D$ to the actual maximum adjacent degree sum if needed. A balanced equality component has even maximum degree $D/2\le\Delta$, so its edge count is at most $K$. Its edges can be colored distinctly. From now on the inequality is strict for every nonempty clique, including in every induced subgraph, by monotonicity of degrees.

## An integral lemma for an arbitrary conflict graph

Let $F$ be a finite graph and let $c$ be real. Say that $F$ satisfies the strict inequality at $c$ if all $c-1-d_F(x)$ are positive and

```math
\sum_{x\in Q}\frac1{c-1-d_F(x)}\lt1
```

for every nonempty clique. This is inherited by induced subgraphs. If a deleted set meets the neighborhood of each surviving vertex at least $b$ times, the remaining graph satisfies the strict inequality at $c-b$, by comparing denominators termwise.

**Clique lemma.** For a graph $J$ on $m$ vertices, let $\bar d_J(x)=m-1-d_J(x)$, and for real $h\ge2$ put

```math
M_h(J)=\max_{Q\text{ a clique of }J}\ \sum_{x\in Q}\frac1{h+\bar d_J(x)}.
```

Allow the empty clique. Then

```math
M_h(J)\ \ge\ \min\left\{1,\frac{2\chi(J)-m}{h}\right\}.
```

*Proof.* Induct on $m$, simultaneously for all $h\ge2$. Put $b=2\chi(J)-m$. There is nothing to show for $b\le0$. If deleting a vertex preserves $\chi$, this increases $b$ by one, and for every remaining vertex the original nondegree is at most its new nondegree plus one. Apply induction at $h+1$ on the smaller graph. The conclusion follows since

```math
\min\{1,(b+1)/(h+1)\}\ge\min\{1,b/h\}.
```

So $J$ is vertex-critical. If its complement is disconnected, $J$ is the join of the induced graphs on the complement components. The chromatic numbers add, hence so do their values of $b$. Their maxima $M_h$ also add, since nondegrees stay internal to each part and cliques can be combined freely. If any part has $b_i\ge h$, induction on that part suffices. Otherwise sum the inductive lower bounds $b_i/h$.

We are left with a vertex-critical graph with connected complement. By [Gallai's theorem, as stated by Stehlík](https://www.sciencedirect.com/science/article/pii/S0095895603000698), $m\ge2\chi(J)-1$, so $b=1$. Indeed, for chromatic number at least three, take a minimal subgraph of the same chromatic number. It spans all vertices by vertex-criticality, and its complement stays connected. Apply [Theorem C here](https://arxiv.org/pdf/1911.09799#page=3) to this critical subgraph. A vertex-critical graph of chromatic number two would be a single edge with disconnected complement. A single vertex gives $1/h$. In every larger case with $b=1$ there is an edge.

* If $\alpha(J)\le2$, the nonneighbors of any vertex other than itself form a clique. Thus with $q=\omega(J)\ge2$ the largest clique contributes at least $q/(h+q)\ge1/h$, since $(h-1)q\ge h$.
* Otherwise take an inclusion-maximal independent set $S$ of size $t\ge3$. Every surviving vertex has a neighbor in $S$, so its nondegree falls by at most $t-1$. Since one color suffices for $S$, the new value of $b$ is at least $1+t-2=t-1$. Induction on $J-S$ at $h+t-1$ gives

```math
M_h(J)\ge M_{h+t-1}(J-S)\ge\frac{t-1}{h+t-1}\ge\frac1h.
```

The last step uses $(h-1)(t-1)\ge h$. This proves the lemma.

**Two ways to finish a coloring.** Suppose $F$ satisfies the strict inequality at $c$ and $p$ is a nonnegative integer.

1. If $|V(F)|\le2p$ and $c\le2p+2$, then $\chi(F)\le p$. Indeed, take $m=|V(F)|$ and $h=2p+2-m\ge2$. Each $h+\bar d_F(x)$ is at least $c-1-d_F(x)$, so $M_h(F)\lt1$. The clique lemma precludes $2\chi(F)-m\ge h$.
2. If $\alpha(F)\le2$ and $c\le2p+1$, the same conclusion holds without a size hypothesis. Suppose $m\ge2p+1$. Write $a$ for the largest nondegree. A vertex attaining it has positive denominator $c-m+a$, so $a>0$. Its $a$ nonneighbors form a clique, each with denominator at most $c-m+a\le a$, contradicting strictness. Now apply part 1.

**Peeling.** For any integer $k\ge0$ let $R=\lfloor 2k+2-c\rfloor\ge0$. Suppose $|V(F)|\le2k+R$. If $k=0$, then $c\le2$ and the singleton inequalities preclude any vertex. Otherwise, while more than $2k$ vertices remain, stop by part 2 if the independence number is at most two. If it is larger, extend an independent triple to a maximal independent set and give that set one color. Replace $k$ by $k-1$ and $c$ by $c-1$. This preserves the strict inequality because every survivor lost at least one neighbor. The new $R$ is exactly one less, and the order bound persists because at least three vertices were removed. At every step with excess order, $R\ge1$, so part 2 is applicable when needed. Once the order is at most $2k$, apply part 1.

This proves the edge bound by applying peeling to the conflict graph, or just to a minimal induced obstruction. All orders and independence numbers here refer to the conflict graph unless specified otherwise. For the extra even-degree assertion, extend the specified induced matching to a maximal one. The remaining conflict graph still has independence number at most two and satisfies the strict inequality at $2K-1=2(K-1)+1$. Apply part 2 with $p=K-1$. Equality components can be handled separately as above.

## Limits of the size argument

One can account for actual deleted neighbors instead of charging one per step. Suppose a subset already uses $r\le K$ colors, and every remaining site has at least $b$ neighbors in that subset. A disjoint palette of $K-r$ further colors suffices if

```math
C-b\le 2(K-r)+2
\quad\text{and}\quad
|V_{\mathrm{remaining}}|\le2(K-r).
```

Alternatively, replace the two conditions by $C-b\le2(K-r)+1$ and independence number at most two on the remaining sites. These are the same two conclusions applied at $c=C-b$. For unrestricted odd degree with $D=2\Delta$, the first condition requires the integer $b$ to be at least $2r+\Delta-2$. A maximal induced matching only guarantees one new neighbor per color. There is no construction here meeting these conditions in general.

Even in the even-degree case the size restriction is substantive. A regular graph of degree at least four and girth at least five has conflict degree $2\Delta(\Delta-1)$ at every site, so ordinary greedy deletion need not remove anything.

## Removing centers while preserving the exact parity budget

The following reductions work at **all orders** and use no computer-assisted input. They can lead to the small-component theorem above, or to any other class for which the desired coloring is known. Write $B(d)=d^2+\lfloor d/2\rfloor^2$ and let $d\ge2$ be an integer upper bound on the maximum degree of the current graph $G$. Let $U$ be a nonempty set of vertices called centers. Put $W=V(G)\setminus U$, and let $X$ be the edges meeting $U$.

**Extension theorem.** Any strong coloring of $G[W]$ with at most $B(d-j)$ colors extends to a strong coloring of $G$ with at most $B(d)$ colors in either of the following cases.

* For $j=1$, each vertex in $W$ has at most one center neighbor. If $d$ is odd require that $U$ be independent. If $d$ is even allow $G[U]$ to have maximum degree at most one.
* For $j=2$, each vertex in $W$ has at most two center neighbors, and $U$ is independent.

In particular one may reduce the degree bound by $j$ under these hypotheses if $\Delta(G[W])\le d-j$. For the two-step reduction it is enough that every degree-$`d`$ vertex outside $U$ sees exactly two centers and every degree-$`(d-1)`$ vertex outside $U$ sees at least one, subject to the upper bound of two. In a regular host the condition becomes exact double coverage of the exterior.

*Proof.* No edge meeting $U$ can join endpoints of two edges of $G[W]$. We therefore need only color $H[X]$ using fresh colors. Its adjacencies include conflicts via edges entirely in $W$.

For $j=1$ and an edge $uv$ with $u\in U$ and $v\in W$, count its **closed** conflict neighborhood within $X$. The edges at $u$ cost at most $d$. No other center sees any exterior neighbor of $u$. Through the other neighbors of $v$ we count at most $d-1$ further edges, one for each. If $u$ has a center neighbor, the latter contributes at most $d-1$ more edges, excluding the already counted edge between the centers. For an edge within $U$, only the two incident stars contribute, costing at most $2d-1$. Thus greedy coloring needs at most $2d-1$ colors for odd $d$ and $3d-2$ for even $d$. These are precisely $B(d)-B(d-1)$.

For $j=2$, take $uv$ as before and put $s=|N_G(v)\cap U|$. The following list covers the closed conflict neighborhood within $X$.

1. All edges at the $s$ centers adjacent to $v$, at most $sd$ edges.
2. At most one further edge at each neighbor of $u$ other than $v$, since one center is already $u$. This costs at most $d-1$.
3. The edges to centers at each exterior neighbor of $v$, at most $2(d-s)$ edges.

Thus the closed size is at most $3d-1+s(d-2)\le5d-5$. For even $d$ this is exactly the new color budget. For odd $d$ the budget is $5d-6$, the upper bound on the **open** conflict degree. Since $d\ge3$, [Brooks' theorem](https://arxiv.org/abs/1401.8023) suffices unless there is a clique $Q$ of size $5d-5$.

For every member of this putative clique its entire closed neighborhood in $H[X]$ would equal $Q$, and all three counts would be tight with no overlaps. Hence $s=2$, both centers adjacent to $v$ have degree $d$, and all their incident edges lie in $Q$. Fix one such center $u$. Every neighbor of $u$ has a second center, by applying tightness to its edge at $u$. These $d$ second centers are distinct. Otherwise for two neighbors $v,w$ with the same second center $z$, the edge $zw$ would be counted at both steps 1 and 2 for $uv$. Thus at least $d+1$ centers each contribute all $d$ incident edges to $Q$. The contributions are disjoint because $U$ is independent. This gives $|Q|\ge d(d+1)>5d-5$, a contradiction.

**Consequences.** In a smallest counterexample there is no such nonempty $U$ giving the indicated degree drop. Conversely, either reduction can be used repeatedly with the updated degree bound. This covers connected regular graphs of unbounded order without appealing to the preprint. For example, start with any number $t\ge d$ of disjoint copies of the complete graph on $d-1$ vertices, taking $t$ a multiple of $d$ and $d\ge3$. Order the vertices by concatenating the copies. Partition the cyclic list into consecutive blocks of $d$, and make a second partition by shifting those blocks one place. Add a distinct center for each block in each partition, adjacent just to that block. Every vertex now has degree $d$, and every consecutive pair in the cyclic order occurs in a common block of at least one partition, ensuring connectivity. Delete all centers and color the original cliques with distinct colors within each clique, reusing the palette between copies. This needs at most $B(d-2)$ colors. The two-step reduction gives $B(d)$ colors for the full graph.

These reductions require suitable center sets. For instance, in a regular host with independent centers and exact double coverage, counting the crossing edges forces $(d+2)|U|=2|V(G)|$. No existence assertion for arbitrary hosts follows.

### A third degree when the starting degree bound is even

Suppose $d\ge4$ is even, $U$ is independent and every vertex of $W$ sees at most three centers. Then any strong $B(d-3)$-edge-coloring of $G[W]$ extends with at most $B(d)$ colors in total. In particular we can lower the degree bound by three if $\Delta(G[W])\le d-3$.

**A clique estimate for the removed edges.** More generally, suppose every exterior vertex sees at most $a$ centers, with $a\le d$. For an exterior vertex $x$, put $C_x=N_G(x)\cap U$. For a nonempty clique $Q$ of $H[X]$, let $P_x$ be the set of centers joined to $x$ by a member of $Q$. Choose $x$ maximizing $r=|P_x|$, and write $s=|C_x|$. Then

```math
|Q|\le sd-(s-r)+r(d-s)+\min\{r,a-r\}(d-1).
```

Indeed, centers in $C_x$ contribute at most $sd-(s-r)$ edges of $Q$, since $s-r$ of their edges to $x$ are missing from $Q$. Exterior neighbors of $x$ contribute at most $r(d-s)$ more edges. Any still uncounted edge $zy$ has $z\in U\setminus C_x$ and $y\in W$ distinct from and nonadjacent to $x$. To conflict with every $ux$ for $u\in P_x$, it must satisfy $P_x\subseteq C_y$. The only possible connector to $ux$ is $uy$, since the centers are independent and $xz$ and $xy$ are absent. Fixing any one member of $P_x$ bounds the number of such $y$ by $d-1$. At each of them at most $a-r$ center neighbors lie outside $C_x$, and at most $r$ edges belong to $Q$. This proves the estimate.

Take $a=3$. For $r=1,2,3$ the respective upper bounds are $5d-6$, $6d-8$, $6d-9$, using $s\le3$ and $d\ge4$. Hence $\omega(H[X])\le6d-8$.

**Coloring.** The same three closed neighborhood counts as in the two-step proof now give

```math
sd+2(d-1)+3(d-s)\le 8d-11
```

at any site with exterior endpoint $x$ and $s=|C_x|$. Thus the maximum conflict degree $D_{X}$ on the removed edges is at most $8d-12$. The available number of new colors is $B(d)-B(d-3)=8d-13$. Greedy coloring works if $D_{X}\le8d-14$, and Brooks' theorem works component by component for $D_{X}=8d-13$ by the clique estimate. In the last case $D_{X}=8d-12\ge13$ and

```math
\omega(H[X])\le6d-8\le D_{X}-4.
```

[Cranston and Rabern, *Graphs with χ = Δ have big cliques*](https://arxiv.org/abs/1305.3526) give a coloring with $D_{X}-1$ colors under exactly these two hypotheses. The palettes are disjoint as before. For odd $d$ this computation would give only $7d-11$ available new colors, so the same proof does not apply.
