# Absorbing simplicial singleton fibres in tough independent blow-ups

15 December 2026. Scoped theorem for [Chvátal's toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). Written self-audit and finite replay only. No independent mathematical review, formalization, priority claim, or unrestricted result.

**Theorem.** Let X be an independent blow-up of a finite simple quotient J, replacing every vertex v with an independent fibre of size b(v) and every edge with a complete join. Assume X has at least three vertices and is 4-tough. Let A comprise the quotient vertices with b(v)=1. Suppose A is independent and the neighbors of every vertex of A form a clique in J. Every other fibre must have size at least three. Then X is Hamiltonian and Hamilton-connected. There is no bound on the number of singleton fibres.

## Reserve one tree edge per singleton

Put B=V(J)−A and c(v)=floor(b(v)/2) for v in B. For a set U⊆A of at least two vertices, deleting all clones of its quotient neighbors leaves the vertices of U isolated, so b(N(U))≥4|U|, with b used additively on sets. The sum of c(v) on those neighbors is at least b(N(U))/3 and thus at least |U|. For |U|=1, connectivity supplies a neighbor and every neighbor has positive capacity. Capacitated Hall (replace a right-side vertex with c(v) slots) assigns one neighbor in B to each singleton, at most c(v) times at v.

For a set D⊆B, any vertex of A not isolated by deleting D has its surviving neighbors within one component of J[B]−D, because they form a clique. Since A is independent, no path through A joins distinct components of J[B]−D. Consequently if that core has at least two surviving components, deleting the full fibres on D in X costs b(D) and leaves at least as many components. The core component count is therefore at most b(D)/4 in this case. In particular J[B] is connected. There must be at least two vertices in B: if none, X is independent, and if just one, connectivity makes X complete bipartite between that fibre and A, which has toughness at most one for order at least three.

## The quotient tree, including prescribed endpoints

For a cycle take e(v)=0 everywhere. For a path between two different specified clones, let e(v) count the specified clones at v, so the total is two. On J[B], request tree degree bounds
```math
f(v)=b(v)+1-c(v)-e(v).
```
If all these bounds are at least two, apply [Ellingham–Nam–Voss, Theorem 6](https://doi.org/10.1002/jgt.10019). Their allowance on D, namely two plus the sum of f(v)−2 over D, is at least the sum of ceil(b(v)/2)−1 over D. The summand is at least b(v)/4 for every b(v)≥3, so this allowance covers the core component count when it is at least two. When it is at most one, the allowance is at least two since every f(v) is at least two.

The only exception has both specified endpoints in one core fibre v of size three or four, making f(v)=1. Since deleting that fibre costs at most four, the remaining core cannot have two components (their separation would require at least eight deletions in X). It is nonempty. If it has one vertex, the core tree is the unique edge and satisfies the bounds. Otherwise choose a core neighbor u of v, delete v, and lower the bound at u by one in the remaining connected core. The adjusted bounds are all at least two. Their tree allowance for D⊆B−{v} is at least 1+b(D)/4. If J[B]−(D union {v}) has at least two components, the earlier toughness estimate bounds its count by (b(D)+b(v))/4, no larger than this allowance. For at most one component the allowance works as well. Attach v as a leaf at u after applying the tree theorem on the smaller core.

Now attach each singleton as a leaf at its assigned neighbor. The resulting spanning tree T of J obeys d_T(v)≤b(v)+1−e(v) on B, and d_T(v)=1 on A. Each singleton is treated as a leaf of the quotient tree; it need not be traversed by a doubled copy of that same tree edge in the final walk.

## Complete the tree and lift

The desired quotient degrees are 2b(v)−e(v). Subtract the tree degrees and call the residual r(v). A singleton endpoint has residual zero; a singleton not an endpoint has residual one; and each core vertex has residual between b(v)−1 and 2b(v)−1. The total is even. Let Z be the set of zero residuals, consisting of at most two singleton endpoints; omit those vertices only from the residual matching problem. By [Tutte completion on residual fibres](TUTTE-PADDING.md), for each D⊆V(J)−Z the sum of r(v) over D must cover the sum of residual weights of singleton components of J−(D union Z), plus one unit for each nonsingleton component of odd residual weight.

Write C for the number of components after deleting in X all fibres at D union Z. It counts each surviving singleton quotient vertex with its original weight b(v) and each nonsingleton quotient component once. The required residual total is at most 2C. If C≥2, then b(D)+|Z|≥4C, so b(D)≥6. Every residual at D is at least two thirds of its original weight (true also for the positive singleton residuals), and hence the available total is at least
```math
\frac23 b(D)\ge \frac{b(D)+2}{2}\ge 2C.
```
If C=1, the demand is at most one because either the quotient survivor is a nonsingleton component, or its sole vertex is a unit fibre with residual one. For nonempty D there is at least one unit available. For empty D, a sole unit survivor is impossible since no core vertices were removed with Z; the nonsingleton survivor has even total residual. If C=0 nothing is required.

A residual multiset exists by the certificate. Its union with the tree is connected and has the target degrees. For the cycle, assign distinct clones to cyclic occurrences in an Euler tour. For the path, use an Euler trail if the two endpoint fibres differ, or count the first and last occurrences of a rooted Euler tour separately if they coincide. The resulting sequence uses exactly the specified quota at every fibre and lifts to a spanning path between the indicated distinct clones. Every consecutive pair has a complete join in X. This uses toughness of X itself, not a toughness assumption on the quotient or the graph obtained by removing the unit fibres.

## A limit of the all-leaves strategy

For any integer t≥4 take 6t independent unit fibres A, and two disjoint cliques in the core quotient, each of order N≥t²; replace each clique vertex by an independent triple. Join every member of A to the entire core. A separating cut of the blow-up must delete either all of A or the entire core, since any respective surviving vertices on both sides make the join connected. In the first case the survivor has at most six components (at most three per complete multipartite block), and at least 6t vertices were removed. In the second case at least 6N vertices were removed, and there are at most 6t surviving components. Thus the blow-up is t-tough. It has a Hamilton cycle: take a spanning path through each block by cycling through its N part labels three times, join the two paths into a cycle using two unit vertices, then insert the other unit vertices on distinct remaining internal path edges. There are 6N−2 available internal edges, enough for the remaining 6t−2 insertions. Yet no quotient spanning tree has all unit fibres as leaves, since deleting all leaves would leave a connected core and the two core cliques are disconnected. These unit vertices are not simplicial in the quotient.

[Primary comparison](https://doi.org/10.7151/dmgt.2527): Ekstein–Teska study generalized products with a path as base, including Hamilton-connectedness; [Kaiser–Kriesell](https://home.zcu.cz/~kaisert/papers/lexipan.pdf) use lexicographic-product walk lifts. The reserve here is a conditional extension of the [independent-fibre case](INDEPENDENT-FIBRE-HAMILTON.md) using simplicial unit fibres. No priority claim. A counterexample to the tree strategy is not a counterexample to Chvátal's conjecture.

[Bounded replay](check_simplicial_singleton_lifts.js) checks the cut certificates, explicit lifts, and obstruction fixtures.
