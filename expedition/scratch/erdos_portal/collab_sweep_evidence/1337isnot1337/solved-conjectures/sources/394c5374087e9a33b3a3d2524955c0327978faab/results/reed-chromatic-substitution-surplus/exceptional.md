# Stability of Reed's bound near clique substitutions

[ProofAtlas importance rank 414](https://www.proofatlas.ai/open-problems/#problem-reed-conjecture-on-chromatic-number), [#2308](https://github.com/1337isnot1337/solved-conjectures/issues/2308), 14 December 2026. Partial theorem extending the [true twin argument](blockers.md). The general conjecture remains open.

**Theorem.** Fix $q$. There are $\epsilon>0$ and $n_0$ such that the following holds. Let $G$ have order $n\ge n_0$. Suppose a graph $J$ on the same vertices is a substitution of cliques on at most $q$ quotient vertices, and

```math
|E(G)\mathbin{\triangle} E(J)|\le\epsilon n^2,
\qquad \omega(G)\ge\omega(J)-\epsilon n.
```

Then $\chi(G)\le\lceil(\Delta(G)+1+\omega(G))/2\rceil$.

In particular, the clique condition is automatic when only edges are added. Another consequence is that one may start with a clique substitution on at least $(1-\delta)n$ vertices and allow the other vertices **arbitrary** neighborhoods, both into the substitution and among themselves. Take $\delta\le\epsilon$ and complete the template by including these vertices in an existing class. This changes at most $\delta n^2$ pairs, and deleting the exceptional vertices costs at most $\delta n$ from a template clique.

## 1. Limiting parameters

Otherwise take a counterexample sequence with $n\to\infty$, $o(n^2)$ edits and clique loss at most $o(n)$. Take subsequences throughout. Fix the quotient, let the class sizes divided by $n$ converge, and move classes of limiting proportion zero into an exceptional set $X$. Also move into $X$ all vertices incident with more than $\rho_n n$ edits, choosing $\rho_n\to0$ slowly enough that $|X|=o(n)$ by counting edited endpoints. On the remaining classes each vertex now has $o(n)$ errors uniformly.

Write $Q$ for their quotient, $b>0$ for their limiting proportions, $L_n=\Delta(G)+1$, $W_n=\omega(G)$ and $P_n=\lceil(L_n+W_n)/2\rceil$. Pass to limits $L_n/n\to L$, $W_n/n\to W$. Then

```math
L\ge\max_i b(N_Q[i]),\qquad
W\ge\max_{K\ {\mathrm{clique}\ of}\ Q}b(K),\qquad
P_n/n\to r=(L+W)/2.
```

The first inequality uses the uniform error bound, and the second uses the clique loss hypothesis. For each component $T$ of $Q$ the fractional cost $\tau_T(b)$ is at most $r$. Again call it tight when equality holds. A tight component attains both maxima at $L,W$ by the fractional bound. Consequently [Sections 1–3 of the preceding proof](blockers.md) apply to every tight component. In particular, for $a=\alpha(T)$, demands with limiting proportions $b$ on $T$ admit an exact coloring with their total divided by $a$ and rounded up.

We use the following further conclusions from those sections.

* Every subset of indices meeting every maximum stable set of a tight $T$ has $b$-weight at least $L$. If its weight is exactly $L$, some maximum stable set meets it in just one index. Indeed choose a rational approximation preserving the comparisons of **all** subset sums with the maximizing closed-neighborhood form, as well as the comparisons in Section 2 there. Apply the hitting-set argument to the scaled integer graph. A hitting set of weight $L$ is inclusion-minimal since $b$ is positive.
* Every edge of a tight $T$ has both ends in a private clique of some maximum stable set, by the edge swap in the [equality proof](equality.md). A single index also belongs to such a clique by freezing it. Projection from the integer expansion preserves these conclusions.

## 2. Components with missing edges

In each tight component take a maximum matching of **missing** template edges among its remaining vertices. Take a subsequence so the matching sizes divided by $n$ converge. For a zero limit remove the endpoints into $X$. All required template edges in that component are then present. Call such a component intact. It may still have extra edges. In each other tight component there are linearly many disjoint missing edges of a single class pair, possibly within a class. Call these components damaged. The number of classes is bounded, and $X$ still has size $o(n)$.

For the moment consider just intact components. For each of their classes $i$ form a bipartite graph of **nonedges** of $G$ between $X$ and that class. By the bipartite matching theorem a minimum vertex cover, with parts $B_i\subseteq X$ and $Z_i$ in the class, has size equal to a maximum matching. Every matching edge of that maximum matching must use exactly one cover vertex and every cover vertex is used. Hence each member of $B_i$ has a designated nonneighbor outside $Z_i$ in the class, distinct for distinct members. Every vertex of $X$ outside $B_i$ is complete to the class outside $Z_i$.

Move all $Z_i$ into the exceptional set, now $Y=X\cup\bigcup_i Z_i$, of size at most $(q+1)|X|=o(n)$. Write $k_i$ for the remaining class sizes. Define subsets $A_x$ of the intact indices as follows.

* For $x\in X$ include $i$ exactly when $x$ is outside $B_i$.
* For $x\in Z_j$ use $A_x=N_Q[j]$. All these required edges are present, including those within class $j$.

Thus $x$ is complete to each remaining class of $A_x$, and $b(A_x)\le L$ for every occurring pattern, after passing to a subsequence fixing the finite collection of patterns. If such a pattern hits every maximum stable set of an intact $T$, it is confined to $T$ and has weight $L$. We say $x$ obstructs $T$. **Such an $x$ has only $o(n)$ actual neighbors outside its pattern**, uniformly, since the classes in its pattern already supply $Ln+o(n)$ neighbors. It cannot obstruct two components.

## 3. Exceptional colors on the intact components

For each intact $T$ pair its obstructing vertices by a maximal matching as in [Section 4](blockers.md). Pairing requires nonadjacency and a common stable set of size $a-1$ outside their patterns in $T$. Give each pair its own color and every unpaired exceptional vertex its own color. Write $c\le |Y|$ for the number of colors used, and $p_T$ for the number of these colors obstructing $T$.

We explain carefully how to extend these colors on each intact component. Actual edges need not be uniform. For an obstructing vertex or pair use the promised $a-1$ indices in the obstructed component and a maximum stable set in every other intact component. Each required class then has all but $o(n)$ vertices available to the color. The same abundance holds for a nonobstructing vertex from $Z_j$ outside its pattern, by the bound on incident edits.

For a nonobstructing original $x\in X$ choose a maximum stable set avoiding $A_x$ in each intact component. The bipartite matchings provide designated nonneighbors. The following refinement ensures that we need at most one such choice for each exceptional color.

Choose a positive constant $\gamma$ so small that every occurring subset sum of $b$ strictly above $L$ exceeds it by more than $2q\gamma$. Take $\gamma$ smaller also than half the smallest $b_i$. For each such $x$ let $A'_x$ include all intact classes with fewer than $\gamma n$ nonneighbors of $x$. This contains $A_x$, and $b(A'_x)\le L$ for large $n$, since $L_n/n\to L$ and the total discrepancy from counting these classes fully is at most $q\gamma n$. If $A'_x$ hits no component, simply avoid it in all components. Otherwise it is confined to one component and is an inclusion-minimal hitting set there. Choose $i\in A'_x$ outside $A_x$, possible since $x$ is nonobstructing. There is a maximum stable set avoiding $A'_x$ except at $i$. Use the designated nonneighbor only at $i$. In all other components avoid $A'_x$ entirely.

Thus each exceptional color needs **at most one** designated vertex across the intact components. Put these in place first. They are distinct by the matchings. Every further choice has at least $\gamma n$ options before exclusions for used vertices and extra edges. Only $o(n)$ vertices have been used, and each of at most $q$ previously chosen class representatives of the same color forbids $o(n)$ more through extra edges. Greedy choices therefore work, including across components.

The cost calculation in [Section 5](blockers.md) uses only the complete adjacencies on $A_x$ and the required template edges within $T$. It still gives

```math
\sum_{i\in T}k_i+p_T\le aP_n.
```

Indeed unmatched obstructors hitting a maximum stable set only at $v$ form a clique complete to its private classes. Summing the closed degrees and clique bounds over that set counts all class vertices twice, each obstructor once and each unmatched obstructor a second time. After using $ac-p_T$ places the remaining demand on $T$ therefore fits into $P_n-c$ colors by the exact rounding statement. Here and in the next section this first assigns palettes of class indices. Section 5 realizes them on actual vertices.

## 4. Using a matching of deletions

Do not use the $c$ exceptional colors on any damaged or nontight component. In each damaged $T$ put $a=\alpha(T)$. The selected missing class pair lies in the private clique of a member $v$ of some maximum stable set $S$ of $T$. Thus both ends of each selected missing edge can take one color together with one vertex from each class of $S$ other than $v$. The latter classes have no required edges to the pair or to one another.

Choose an integer $s=o(n)$ large enough that for **every** damaged $T$

```math
s\ge\sum_{i\in T}k_i-a(P_n-c).
```

This is possible since $\sum_{i\in T} b_i=ar$ by equality and $c=o(n)$. Choose $s$ disjoint missing edges from the linear matching of each designated type. Give them distinct colors within each component, using disjoint blocks across damaged components in the $P_n-c$ palette. This uses only $o(n)$ special colors, with at most one prescribed pair on any color globally. For each such color also request its $a-1$ further classes as just described, in its own component.

The demand left in this component has total $\sum k_i-(a+1)s\le a(P_n-c-s)$ and the same limiting proportions as before. Exact rounding gives a palette assignment in its other $P_n-c-s$ colors. A nontight component uses at most $P_n-c$ colors by [fractional rounding](FRACTIONAL-SURPLUS.md), since it has strict limiting slack. Components reuse the palette.

## 5. Avoiding the extra edges

Place all prescribed pairs first. For each remaining class in turn biject its unassigned vertices to its unfilled palette requests. Each class has linearly many such vertices because only a sublinear number have been placed. Each unfilled request for that class uses it once, and all the other classes on the same color have no required edges to it. This also holds for the further requests accompanying a prescribed pair. Each vertex forbids only $o(n)$ requests via its incident extra edges to already placed vertices. Conversely, each request forbids only $o(n)$ vertices since there are at most $q+1$ already placed vertices on its color. The bipartite graph of allowed assignments has minimum degree greater than half the common part size. Hall's condition follows, by considering subsets up to half the part and larger subsets separately. A perfect matching completes this step.

We have a proper $P_n$-coloring, a contradiction. The use of the extra designated pair in Section 4 only concerns colors with the two endpoints already placed. Their mutual nonedge is guaranteed, and their other class requests have distinct indices.

## Audit and limitations

The argument needs the lower bound for the actual clique number. A small edit count alone permits a linear drop, for instance on deleting a perfect matching from a complete graph. No claim is made for arbitrary edit distance without that condition. Sparse errors at high-degree vertices are handled before using any uniform error estimate. The two uses of matching are separate. The first keeps scarce nonneighbors available despite arbitrary exceptional adjacency. The last assigns colors avoiding extra edges after all prescribed pairs are fixed.

Sources, target and previous partial results are in the [equality](equality.md) and [hitting-set](blockers.md) notes.

See the [written review, source comparisons and scope limits](SUBSTITUTION-AUDIT.md).
