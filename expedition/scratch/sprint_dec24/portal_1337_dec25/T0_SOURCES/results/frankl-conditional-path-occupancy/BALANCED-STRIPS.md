# Frankl's conjecture: balanced complete bipartite strips with arbitrary attachments

**Status:** Restricted structural theorem and weighted transfer criterion. Direct written audit only; no independent mathematical review, formal verification, or priority claim. The unrestricted conjecture remains open.

The [general strip theorem](CARTESIAN-STRIPS.md) treats arbitrary bipartite cross-sections, with a fixed rare rail rather than requiring every label to be rare.

## Statement

For each $`r\ge 1`$ and $`z>0`$ there are constants $`m=m(r,z)`$ and $`\eta=\eta(r,z)>0`$ with the following property. Suppose a finite simple graph contains an induced copy of $`P_n\square K_{r,r}`$, with outside neighbors allowed only at its two end columns. Weight a maximal independent set by $`z`$ to the power of its number of selected strip vertices, times any nonnegative weight on the exterior and end-column traces. Assume a positive total weight. Then each vertex in column $`k`$ has probability at most $`1/2-\eta`$ whenever $`k-3\ge m`$ and $`n-2-k\ge m`$. This bound holds separately in every feasible fixed exterior and end-column trace.

In particular, $`z=1`$ and a bipartite host yield an adjacent pair of rare vertices in every sufficiently deep column, proving the graph formulation of Frankl's conjecture for this class. For $`r\ge2`$ the internal vertices have degree $`r+2`$, not two, and the exterior need not have any local low-degree structures. The statement gives a condition on an induced subgraph, not an assertion for hosts of bounded width.

## Counting with a two-column state

Write the two sides of $`K_{r,r}`$ as $`L,R`$. A column subset is independent precisely when it is empty or is a nonempty subset of one side. For column subsets $`A,B,C`$ in order, require $`A\cap B=B\cap C=\varnothing`$; this controls the edges between columns. Domination of every vertex of the middle column is equivalent to
```math
A\cup B\cup C\cup N(B)=L\cup R,
```
where $`N`$ is the open neighborhood operator in $`K_{r,r}`$. There are no extra edges to the outside at any internal column. When $`B=\varnothing`$, this equality is possible exactly when $`A,C`$ are the full opposite sides, in either order.

Take as states all ordered pairs $`(A,B)`$ of disjoint independent column subsets, with the additional requirement that if either set is empty then the other is a full side. Every pair of consecutive internal columns of an independent dominating set meets this requirement, by the empty-column test. Allow a directed transition $`(A,B)\to(B,C)`$ exactly when both states are allowed and the displayed domination equality holds. Give the transition weight $`z^{|C|}`$; let $`T`$ be the nonnegative matrix of these weights, using zero for forbidden transitions.

Fix the exterior trace and columns $`1,2,3,n-2,n-1,n`$, on the range in the theorem with $`m\ge1`$. For a nonempty fiber the initial state $`s=(A_2,A_3)`$ and final state $`t=(A_{n-2},A_{n-1})`$ are allowed. Independence or domination requirements outside the strip, and at columns $`1,2,n-1,n`$, now depend only on the fixed data. Each walk of length $`n-4`$ from $`s`$ to $`t`$ lists the remaining column choices and checks the domination at consecutive columns $`3,\ldots,n-2`$. It gives precisely one completion, and conversely. The transfer weight omits only the fixed columns $`1,2,3,n`$; the fixed $`n-2,n-1`$ weights are already counted by their transitions. Thus the conditional probability of occupancy of label $`x`$ in column $`k`$ is
```math
\frac{(T^a E_x T^b)_{s,t}}{(T^{a+b})_{s,t}},\qquad a=k-3,\quad b=n-1-k,
```
where $`E_x`$ indicates states whose second column contains $`x`$. Using the theorem's convenient stronger $`n-2-k\ge m`$ gives $`b\ge m`$ as needed. The extra conditioned columns can be averaged out after the bound is established.

## Primitivity, uniformly over all boundary states

There are routes between the two canonical states $`(L,R)`$ and $`(R,L)`$ by alternating full sides. From any state $`(A,B)`$, reach a canonical state as follows.

- If $`B`$ is a full side, append the full opposite side.
- If $`B`$ is a nonempty proper subset of side $`S`$, append $`S\setminus B`$, then the full opposite side, then $`S`$. In the first transition, $`B`$ dominates the opposite side and the complement covers the rest of $`S`$. In the second, the new middle column $`S\setminus B`$ dominates the opposite side and $`B`$ covers its complement. The third transition has a full middle column, which dominates its own column.
- If $`B`$ is empty, $`A`$ is full by the state condition. Append the opposite side from $`A`$, then append $`A`$.

Every path described is valid and uses at most three transitions to either canonical state. To choose a specified canonical state takes at most four. Reversal of a transition exchanges $`(A,B)`$ and $`(B,A)`$ at every state and reverses the arrow: the middle domination condition is symmetric in the two outside columns. This is a statement about permitted arrows, independent of their weights. Consequently from either specified canonical state there is a route of length at most four to every state. At $`(L,R)`$ there are closed walks of lengths 2 and 3, by repeating respectively $`L,R`$ and $`L,R,\varnothing`$. From any state to any other, concatenate a route to $`(L,R)`$, some of these closed walks, and a route to the destination. The two route lengths sum to at most eight, and every integer at least two is a sum of twos and threes. In particular $`T^{10}`$ is entrywise positive.

## Strict deficit by symmetry

Let $`\lambda`$ be the Perron root and let $`u`$ and $`v`$ be respectively positive right and left Perron vectors; normalize $`vu=1`$. Primitivity gives $`\lambda^{-d}T^d\to uv`$. For all the finitely many ordered pairs of boundary states, the bridge occupancy above therefore tends uniformly to $`vE_xu`$ as $`a,b\to\infty`$. This is the marginal of the probability distribution $`\pi_j=v_j u_j`$ on states.

Permutations within the two sides and bijections interchanging the sides commute with $`T`$; transition weights depend only on column size. Uniqueness of the positive Perron directions implies that $`\pi`$ is invariant. It follows that every label $`x`$ has the same limiting probability
```math
p=\frac{1}{2r}\sum_{j=(A,B)}\pi_j |B| .
```
Every column uses at most $`r`$ labels. Empty columns have strictly positive probability $`\pi_{\varnothing}=\sum_{j=(A,\varnothing)}\pi_j`$, since these states are allowed and the Perron vectors are positive. Therefore $`p\le(1-\pi_{\varnothing})/2`$. Choose $`m`$ large enough for all the finite state-pair bridge errors to be at most $`\pi_{\varnothing}/4`$, and set $`\eta=\pi_{\varnothing}/4`$. This proves the bound for each fully specified nonempty fiber. Any exterior and end-column weights and the summing over omitted boundary data simply give convex combinations of such conditional probabilities.

## General transfer criterion and its limits

For any finite cross-section $`H`$, use as states ordered pairs of disjoint independent sets of $`H`$ and the same transition rule $`A\cup B\cup C\cup N_H(B)=V(H)`$. Suppose all boundary pairs arising after a bounded number of internal columns belong to a single primitive transition class, with no valid bridge between those pairs passing outside the class. If an automorphism group is transitive on $`V(H)`$, and the weighted stationary mean column size is strictly smaller than $`|V(H)|/2`$, the same bridge proof yields a strict uniform deficit for every deep vertex. Positivity of a nonmaximum-size state is a simple way to get this inequality when all independent sets of $`H`$ have size at most $`|V(H)|/2`$. One cannot just assume primitivity, transitivity, or a strict deficit for arbitrary cross-sections. The proof above verifies all three for $`K_{r,r}`$ with arbitrary $`r`$.

## Prior art and audit

- [Bruhn, Charbit, Schaudt and Telle](https://arxiv.org/html/1212.4175) prove the graph formulation and cite several graph classes. Their Lemma 10 settles existence in graphs with a degree-two vertex in each side; that sufficient condition need not apply to the strip host. For example one can choose $`r\ge3`$ and attach each end vertex by one edge to a fresh copy of a sufficiently large complete bipartite graph on matching bipartition classes. All degrees can then exceed three. For $`r\ge3`$ a cross-section itself contains a $`K_{3,3}`$, so the subcubic and series-parallel results do not apply. For $`r\ge2`$, two consecutive columns contain an induced 6-cycle: take the same two left labels in both columns and a different right label in each. This also excludes chordal bipartite graphs. No noncontainment is claimed for all other known classes.
- [Euler, Oleksik and Skupień](https://pldml.icm.edu.pl/articles/30146434.pdf) count maximal independent sets in several grid graphs by state matrices. [Maximal independent sets in grid graphs](https://onlinelibrary.wiley.com/doi/10.1111/itor.12291) should be consulted for transfer enumeration of grid graphs; the counting technique is not new. The scope here is arbitrary attachments, all conditioned boundary states, and strict vertex rarity from primitivity and symmetry for balanced complete bipartite cross-sections of any width.
- Primary-source searches for the graph formulation on Cartesian products, ladders and complete bipartite strips did not locate an earlier matching arbitrary-host conditional theorem. This is a scoped search, not a priority guarantee.
