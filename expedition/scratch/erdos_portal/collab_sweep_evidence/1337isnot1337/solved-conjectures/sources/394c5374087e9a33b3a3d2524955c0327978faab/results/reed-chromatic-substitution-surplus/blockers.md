# Reed's bound with a bounded number of large true twin classes

Partial theorem for [ProofAtlas 414](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number), [#2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308), 14 December 2026. A true twin class consists of vertices with identical closed neighborhoods. These vertices form a clique and every outside vertex is adjacent to all of the class or to none of it.

**Theorem.** For each fixed positive integer $q$ there are $\epsilon>0$ and $n_0$ such that the ordinary Reed bound

```math
\chi(G)\le\left\lceil\frac{\Delta(G)+1+\omega(G)}2\right\rceil
```

holds if $n=|V(G)|\ge n_0$ and at most $q$ true twin classes cover at least $(1-\epsilon)n$ vertices. The remaining vertices may induce an arbitrary graph.

Consequently every clique substitution over a fixed quotient satisfies Reed for sufficiently large **total** order, even with bounded entries, vanishing proportions and multiple scales of growth. This settles all unbounded affine rays in the ordinary version of the [periodicity result](AFFINE-RAY-PERIODICITY.md). It leaves general Reed open, since a graph may have only singleton twin classes.

## 1. Three properties of a connected equality graph

Use [the fractional equality proof](equality.md). Let $F$ be connected, with $\chi_f(F)=(L+W)/2$, where $L=\Delta(F)+1$ and $W=\omega(F)$. Put $a=\alpha(F)$. Every maximal stable set has size $a$. For **any** maximum stable set $S$, every vertex $x$ has $m_x=|N_F[x]\cap S|$ equal to one or two, and for each $v\in S$ its private set

```math
C_v=\{x:N_F[x]\cap S=\{v\}\}
```

is a clique of size $W$. These conclusions hold for every $S$ because the freezing argument there can prescribe the whole set. Also $|V(F)|=a(L+W)/2$.

**Hitting sets.** If $A\subseteq V(F)$ meets every maximum stable set, then $|A|\ge L$. The assertion is sharp by taking any closed neighborhood, since every maximum stable set is maximal.

Suppose $|A|\lt L$. An optimal fractional coloring, normalized to a distribution, is supported on maximum stable sets and gives each vertex probability $2/(L+W)$. Indeed counting total incidence forces equality both in the vertex loads and in the set sizes. Thus the expected number of hits is less than two. Choose a maximum stable set $S$ meeting $A$ just at $v$. Then $C_v\subseteq A$ by single swaps. For $w\in S$ distinct from $v$, let $D_{vw}$ consist of vertices meeting $S$ in their closed neighborhood precisely at $v,w$. The union $C_v\cup C_w\cup D_{vw}$ outside $A$ is a clique, since any nonadjacent pair there could replace $v,w$ to avoid $A$. Hence at least $|D_{vw}|$ members of $C_w\cup D_{vw}$ belong to $A$. These sets are disjoint as $w$ varies. Together with $C_v$ they give

```math
|A|\ge W+\sum_{w\ne v}|D_{vw}|=|N_F[v]|=L,
```

using regularity. This also covers $a=1$ with an empty sum.

**The integer lattice.** Suppose $F$ is a positive clique substitution on a connected graph $T$. Maximum stable sets project exactly to maximum stable sets of $T$. Their incidence vectors generate, by signed integer combinations, every integer vector of total divisible by $a$. In fact every edge between modules is realized by swapping representatives in two maximum stable sets, by the last swap in the equality proof. Subtracting gives each edge difference of unit vectors. Along paths these generate every zero-sum integer vector. Any one maximum set supplies total $a$.

**Uniqueness.** The fractional coloring dual of $T$ at the size vector of $F$ has unique optimum $\mathbf1/a$. Any such optimal dual lifts by repeating its value throughout each clique, which preserves feasibility and optimality. Apply uniqueness on $F$.

## 2. Passing to a limit

If the theorem fails, take counterexamples of orders $n\to\infty$ covered by at most $q$ classes except for $o(n)$ vertices, by taking $\epsilon=1/j$ and $n_0=j$ successively. Pass to a subsequence on which the quotient of the chosen classes is fixed and all sizes divided by $n$ converge. Move classes of limiting size zero into the exceptional set $X$. Then $|X|=o(n)$. Write $Q$ for the remaining quotient, $k$ for its actual size vector and $b=\lim k/n$, positive on $Q$. Each $x\in X$ sees a union of classes of $Q$, indexed by $A_x$. Pass to a further subsequence with the same collection of occurring subsets $A_x$. Put

```math
L=\max\left(\max_{i\in Q} b(N_Q[i]),\ \max_{x\in X} b(A_x)\right),
\qquad W=\max_{K\ {\mathrm{clique}\ of}\ Q} b(K),
\qquad r=(L+W)/2,
```

omitting the second maximum when $X$ is empty. The actual closed-degree and clique maxima $L_n,W_n$ divided by $n$ converge to $L,W$, since the omitted vertices affect each count by at most $|X|$. Write $P_n=\lceil(L_n+W_n)/2\rceil$.

For each connected component $T$ of $Q$ we have $\tau_T(b)\le r$, by the ordinary fractional bound applied to clique substitutions and then scaling and continuity. Here and below a demand on $T$ is restricted to $T$. Call $T$ tight in case of equality. In a tight component both its closed-degree maximum and its clique maximum at $b$ must equal $L,W$ individually.

We will use integer equality graphs for all tight components at once. To justify this even for irrational $b$, consider the finite list of rational linear forms consisting of all the neighborhood and clique sums and the sums on the occurring $A_x$. Include each component's dual vertex objectives and the half-sums of each possible degree and clique form. Choose a positive rational vector with exactly the same comparisons between the forms as at $b$. The tied forms impose a rational linear subspace, with rational points dense in it, and all other comparisons are strict. Scale this vector to positive integers $h$. Denote the resulting maxima by $L_h,W_h$. For each tight $T$, its clique substitution $F_T$ of sizes $h$ attains the fractional bound $(L_h+W_h)/2$. Its independence number is $a_T=\alpha(T)$. Section 1 applies, and the unique dual optimum $\mathbf1/a_T$ persists at $b$ since all dual vertex comparisons are preserved.

## 3. The integer coloring near a tight component

For a tight $T$, put $a=a_T$. If integer demands $d$ on $T$ satisfy $d/n\to b|_T$, then for all large indices they can be colored with

```math
\left\lceil\frac{\sum_{i\in T}d_i}{a}\right\rceil
```

colors. Add fewer than $a$ units at a fixed vertex to make the total divisible by $a$. This does not affect the limit. Let $M$ have as columns all incidence vectors of maximum stable sets of $T$. Since the dual optimum at the limiting demand is unique and there are only finitely many dual vertices, the same constant dual is optimal on a neighborhood. Thus each demand $u$ there has a fractional coloring of cost $\sum_i u_i/a$. Counting incidences forces exact loads and maximum sets only, so $u=M z$ for some $z\ge0$.

For the padded demand, still called $d$, choose fixed $\eta>0$ small enough that $d/n-\eta M\mathbf1$ lies in this neighborhood for all large indices. It follows that $d=M z'$ with each entry of $z'$ at least $\eta n$. Round down. The residual $d-M\lfloor z'\rfloor$ has bounded nonnegative integer coordinates and total divisible by $a$. By Section 1 each possible residual is a signed integer combination of columns. Fix one such combination for each of the finitely many residuals. Adding those coefficients to the floors leaves all counts nonnegative eventually. The resulting exact integral representation has the required number of columns, counting multiplicities. Discard padding. This proves the claim, including $T$ a singleton.

## 4. Coloring the exceptional vertices

Say $x\in X$ obstructs a tight component $T$ if $A_x$ meets every maximum stable set of $T$. In $F_T$ the corresponding union of cliques meets every maximum stable set and therefore has at least $L_h$ vertices. But $h(A_x)\le L_h$. Hence **$`x`$ obstructs at most one tight component**, and if it does it has no neighbors in any other component of $Q$. Indeed the positive weights in the obstructed component already exhaust the allowed total. Its nonneighbors in $T$ contain a stable set of size $a_T-1$. Indeed the hitting set in $F_T$ has size exactly $L_h$ and the expected number of hits in Section 1 is still strictly below two.

Within the set $X_T$ obstructing one component, pair off vertices by a maximal matching of the following allowed pairs. The two must be nonadjacent in $G$ and have a common stable set of $a_T-1$ nonneighbors in $T$. Denote unmatched vertices by $U_T$. Give every pair one color and every other vertex of $X$ its own color, all these colors distinct across groups. There are $c\le |X|=o(n)$ such colors. In the palette of $P_n$ colors they fit for all large indices since $r>0$.

For a tight $T$, extend each exceptional color to one vertex of every class in a maximum stable set of $T$ avoiding the neighbors of its exceptional users, except that a color obstructing $T$ uses a set of size $a_T-1$. These choices exist by construction, since a pair obstructing another component misses $T$ entirely. Use fresh vertices in the indicated classes for each color, possible since all their sizes are linear in $n$. The total demand served on $T$ is

```math
a_T c-p_T,\qquad p_T=(|X_T|+|U_T|)/2 .
```

## 5. Paying for the lost places

Fix a maximum stable set $S$ in a tight $T$. In the quotient write $C_v$ for the private indices of $v\in S$. They form a clique, and all indices meet $S$ once or twice in their closed neighborhoods by Section 1 applied to $F_T$. Let $U_v$ be those $x\in U_T$ with $`A_x\cap S=\{v\}`$. Each $x\in U_v$ sees every class in $C_v$, since replacing $v$ by a missed index would avoid $A_x$. Also $U_v$ is a clique, since two nonadjacent members would have the common witness obtained by dropping $v$ from $S$, contradicting maximality of the matching. Thus for each $v\in S$ we have

```math
L_n\ge k(N_T[v])+|\{x\in X_T:v\in A_x\}|,
\qquad
W_n\ge k(C_v)+|U_v|.
```

Sum both inequalities over $S$. Each class contributes its actual size twice, either in two closed neighborhoods or in one neighborhood and one private clique. Each obstructing vertex contributes at least once, each unmatched obstructing vertex at least twice, counting the private clique for a single hit. Consequently

```math
a_T(L_n+W_n)\ge2\sum_{i\in T}k_i+|X_T|+|U_T|
=2\left(\sum_{i\in T}k_i+p_T\right).
```

The residual total is at most $a_T(P_n-c)$. Its vector divided by $n$ has the same limit as before. Section 3 colors it within the remaining $P_n-c$ colors. A component that is not tight uses none of the first $c$ colors and needs at most $\lceil\tau_T(k)\rceil+|T|-1$ by [fractional rounding](FRACTIONAL-SURPLUS.md). Its strict limiting gap to $r$ absorbs this bounded cost and $c=o(n)$. Components reuse the palette because they have no edges between them. This contradicts the choice of counterexamples.

## Scope and audit

This is a compactness proof with no numerical cutoff asserted. Its conclusion is stronger than checking individual residues on fixed affine rays. It permits arbitrary edges among exceptional vertices, but needs uniform adjacency from each such vertex to each large class. A vertex with almost complete adjacency to a class cannot be treated as complete in the private-clique argument. The order of the limiting quotient is fixed throughout.

The fractional inputs, [original target and earlier work](equality.md) are as in the companion note. A bounded additional search for Reed under blow-ups, lexicographic products, neighborhood diversity and true twins returned the existing partial results and class-specific theorems. The lattice proof uses signed combinations only after reserving positive multiplicity for every column. The matching uses maximality, so no assumption of a perfect matching or of pairwise disjoint obstructions within a component is needed.

See the [written review, source comparisons and scope limits](SUBSTITUTION-AUDIT.md).
