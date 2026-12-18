# Eventual closure of Reed's bound under arbitrary substitutions

Partial theorem on [ProofAtlas 414](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number), [#2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308). This addresses the nonuniform modules in the [initial comparison](PROOF.md). It uses the [fractional equality argument](equality.md), the [hitting-set and integer lemmas](blockers.md) and the [exceptional-vertex construction](exceptional.md).

Say a graph satisfies Reed if $2\chi\le\Delta+1+\omega+1$, equivalently the ordinary rounded bound. A module is a vertex set such that each outside vertex sees all of it or none of it. A substitution replaces the vertices of a quotient by nonempty graphs, with complete adjacency across a quotient edge and no adjacency across a missing edge.

**Theorem.** For every $q$ there is $N(q)$ such that a graph of order at least $N(q)$ obtained by substitution on a **connected** quotient of order at most $q$ satisfies Reed whenever each module satisfies Reed. There are no restrictions on relative sizes, module structure or the growth of their chromatic numbers. An [explicit cutoff](cutoff.md) follows from the numerical version of the argument.

In particular, for fixed $q$ the order of a vertex-minimal counterexample admitting such a decomposition into at least two modules is bounded in terms of $q$. This does not bound the order of a quotient needed to represent a general graph.

## 1. Local equality becomes global

For a vertex $i$ let $W_i$ denote the largest size of a clique through it. For a connected graph, if

```math
2\chi_f=\max_i(\deg(i)+1+W_i),
```

then all $W_i$ are equal, the graph is regular and the conclusions of [Theorem 1](equality.md) hold.

Indeed, in the matrix proof replace $W\mathrm{Id}$ by the diagonal with entries $W_i$. The preimage count at $i$ uses at most $W_i-1$ choices even on induced subgraphs since the private clique contains $i$. Thus the same weighted inequality and separation hold, with the positive support confined to rows attaining the displayed maximum. In the exchange identity the term at $v$ becomes $W_v p_v-p(C_v)$, still nonnegative. Hence the private clique through $v$ has size $W_v$ and swaps preserve both optima. Outside vertices cannot extend that clique since it contains $v$. This gives full support, freezing and realization of every edge by a swap just as before. In a swap $v$ to $u$ the private clique stays the same set, consisting of all vertices outside the unchanged stable remainder with no neighbor there. Thus $W_v=W_u$. Connectivity makes the clique sizes constant. All rows attain the maximum, so degrees are constant too.

For positive weights $b$ on a connected quotient $T$, the local fractional bound reads

```math
2\tau_T(b)\le\max_{i\in T,\ K\ni i}\big(b(N_T[i])+b(K)\big),
```

where $K$ ranges over cliques. Apply the preceding matrix inequality at unit demand on the integer clique expansion and then scale and use continuity. If equality holds, choose positive integers $h$ preserving the comparisons of all subset sums, the half-sums of neighborhood and clique forms and the dual vertex objectives at $b$. This is the rational subspace argument of [Section 2](blockers.md). The clique expansion by $h$ attains local equality, hence global equality by the preceding paragraph. Consequently at $b$ every center has the same closed weight, the largest clique weights through the centers are identical, and every center achieves the maximum in the local bound. The hitting-set and integer lemmas of the preceding notes apply.

## 2. Which modules can matter at leading order?

Suppose there is a sequence of counterexamples of order $n\to\infty$. Fix the connected quotient $Q$ by passing to a subsequence. We may assume at least two quotient vertices since the one-module case is the hypothesis. For module $i$ write $n_i,k_i,w_i,d_i$ for order, chromatic number, clique number and maximum degree. We have

```math
n_i-k_i\ge k_i-w_i\ge0,\qquad
d_i+1+w_i\ge2k_i-1.
```

The first follows by maximal complement matching and the second is the module hypothesis. Set $L_n=\Delta(G)+1$, $W_n=\omega(G)$ and $P_n=\lceil(L_n+W_n)/2\rceil$. Pass to limits after division by $n$ for all parameters and write $b_i=\lim k_i/n$, $L=\lim L_n/n$, $W=\lim W_n/n$, $r=(L+W)/2$. A neighbor of a largest module sees it entirely, so $L\ge1/q$.

Consider the connected components $T$ of the quotient on indices with $b_i>0$. For $i\in T$ and a clique $K$ of $T$ containing $i$, with $N_Q(i)$ open, we have

```math
\begin{aligned}
L_n+W_n
&\ge d_i+1+\sum_{j\in N_Q(i)} n_j+\sum_{j\in K} w_j
\\ &\ge k(N_Q[i])+k(K)-1
 +\sum_{j\in N_Q(i)\setminus K}(n_j-k_j).
\end{aligned}
```

For the second line pair the two contributions from each other member of $K$, and use the module hypothesis once at $i$. Thus $\tau_T(b)\le r$ by Section 1. Call $T$ tight when equality holds. All centers of a tight component attain local equality in the limit, so for every maximizing clique through each $i$, every neighbor $j$ outside that clique has $n_j-k_j=o(n)$. In particular every zero-demand neighbor of a tight component has order $o(n)$, where zero demand means $b_j=0$.

**A noncomplete tight component has $n_j-w_j=o(n)$ at every index.** In its integer equality graph from Section 1 no vertex is simplicial. Indeed in a connected regular graph a clique closed neighborhood would be an entire component. For any index $j$, there are therefore two nonadjacent neighbor indices $i,\ell$. Put representatives of both into a maximum stable set by freezing. The private clique through the representative of $i$ excludes class $j$, which meets both members. Its projected indices give a maximizing clique through $i$ at $h$ and hence at $b$. The preceding inequality gives $n_j-k_j=o(n)$, as required by $k_j-w_j\le n_j-k_j$.

Choose one maximum clique inside every module of each such component. These are exact clique substitutions of limiting sizes $b_i$. It follows that $L$ and $W$ individually dominate the closed and clique weights in these components. Their half-sum equals the fractional cost, so both maxima are attained. In particular the hitting threshold in these components is $L$.

For a **complete** tight component $T$, let $H_T$ be the join of its modules. Here $\sum_{i\in T}b_i=r$. Its own closed and clique maxima divided by $n$ tend to $L,W$ individually. To see this, use the same inequality with $K=T$ and no external neighbors in the calculation for $H_T$. Their sum has lower limit at least $2r$, and each is bounded above by its ambient counterpart. In particular $|H_T|/n$ has limit at least $L$.

## 3. A common palette for the tight components

Put into $X$ all vertices in zero-demand modules adjacent to tight components and all vertices left outside the chosen cliques of noncomplete tight components. We have $|X|=o(n)$. Each member has complete or empty adjacency to each module of a complete tight component.

For a complete tight component $T$ let $X_T$ be those vertices of $X$ complete to $H_T$. Each sees at least $Ln+o(n)$ vertices there. Thus for large $n$ it has no neighbors in any **other** positive-demand component, since it belongs to a zero-demand module and adjacency to any other positive-demand module adds a positive limiting proportion. In particular the $X_T$ are disjoint. On each $X_T$ pair off nonadjacent vertices by a maximal matching, giving each pair or singleton one distinct color. If $p_T$ colors are used,

```math
2p_T\le |X_T|+\omega(G[X_T]).
```

Take the clique number of an empty graph to be zero.

Remove the sets $X_T$ temporarily from $X$. For the remaining exceptional vertices and the chosen cliques of noncomplete tight components use [Sections 2–3 of the exceptional construction](exceptional.md), with the **ambient** $L_n,W_n$ and scaling $n$. Here every such component is intact. The chosen cliques have the required adjacencies across their quotient and the number of vertices outside them within each noncomplete tight component is sublinear. All estimates in the exceptional construction use the ambient order for normalization, so the cliques need not cover almost all of the ambient graph in this application. The argument only needs the positive limiting sizes, the hitting threshold $L$, the upper bounds on actual degrees and clique sizes, and the exact integer lemma. For clarity, the steps are the following.

1. Take minimum bipartite covers of missing edges between the remaining exceptional vertices and each chosen clique. Move the covering clique vertices to the exceptional side. This leaves $o(n)$ exceptional vertices in total. For each exceptional vertex record the classes guaranteed completely adjacent by the cover, using its closed quotient neighborhood for a moved clique vertex.
2. Obstruction of a component means that the recorded classes hit every maximum stable set there. Such a vertex already sees $Ln+o(n)$ vertices there. It has no adjacency to a complete tight component. This follows from module uniformity and the positive limiting order of each module there. For each noncomplete tight component pair its obstructors as in the exceptional construction, leaving every other exceptional vertex single.
3. Give all these pairs and singletons distinct colors, also distinct from the colors reserved for the removed $X_T$. Extend on the chosen cliques using the designated nonneighbors and the matching cost calculation of the linked proof. A color reserved for a removed $X_T$ misses every noncomplete tight component and uses a full maximum stable set in each. Thus if $c=o(n)$ colors are used on the entire enlarged exceptional set, the remaining demands on each noncomplete tight component fit in $P_n-c$ colors by the same calculation. If there are no such components simply use distinct colors on the remaining exceptional vertices.

This colors the noncomplete tight components and the enlarged exceptional set. In particular, any exceptional color shared by two vertices has no neighbors in a complete tight component other than the one, if any, to which its pair was assigned.

Now extend to each complete tight component $T$. The join $H_T$ itself satisfies Reed. Indeed take one module using its Reed bound and the rest using twice the chromatic number at most order plus clique number. The closed maximum of the first module increases by the order of the rest, and clique numbers add. This is the elementary [join argument of Rabern, Proposition 6](https://arxiv.org/pdf/math/0604499#page=2), also valid for a single module. Since $X_T$ is complete to the join, the ambient closed maximum is at least its closed maximum plus $|X_T|$, and the ambient clique number is at least its clique number plus $\omega(G[X_T])$. Therefore

```math
2\chi(H_T)+2p_T\le L_n+W_n+1,
\qquad \chi(H_T)+p_T\le P_n.
```

Avoid the $p_T$ colors on $X_T$. Every other exceptional color misses at least one whole module of $T$. A singleton outside $X_T$ misses a module by uniform adjacency. A pair belongs to some other obstruction group and misses the whole join. Assign each of these colors to such a module. This prescribes only $o(n)$ colors even if all go to one module, while each module needs linearly many. Fill out disjoint palettes of sizes $k_i$ using the displayed inequality and relabel the module colorings. Different positive-demand components have no edges between them.

## 4. Finishing and scope

Reserve a block of $\sum_{b_i=0}k_i=o(n)$ colors disjoint from the $c$ exceptional colors. Use it to color the remaining zero-demand modules with disjoint palettes. They have no edges to the tight components, so the block may overlap the colors used there. Each remaining positive-demand component has strict fractional slack. By [rounding on its fixed quotient](FRACTIONAL-SURPLUS.md), it fits in the palette avoiding both reservations for all sufficiently large indices. This gives a proper $P_n$-coloring, a contradiction.

For the minimal-counterexample statement, every proper module is a smaller induced graph and hence satisfies Reed by minimality. A vertex-minimal counterexample is connected, so its quotient is connected. The theorem gives the stated restriction.

The module hypothesis is used at each center in Section 2 and in the complete joins. Connectedness prevents an arbitrarily large disjoint component from masking the order of a small fixed counterexample. The proof supplies no uniform cutoff independent of quotient size. The earlier [source screen](https://github.com/1337isnot1337/solved-conjectures/issues/2308#issuecomment-7717242475) was supplemented with searches for graph expansions, substitution closure, lexicographic products and modular decomposition, including [hole expansions](https://arxiv.org/abs/1205.0731).

See the [written review, source comparisons and scope limits](SUBSTITUTION-AUDIT.md).
