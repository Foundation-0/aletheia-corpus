# Tuza’s conjecture when no triangle has two high-multiplicity edges

**Status:** Proved restricted theorem; the unrestricted conjecture remains open. Direct written audit only; no independent mathematical review, formal verification, or priority claim.

Let G be a finite simple graph. As usual, let ν be the maximum number of pairwise edge-disjoint triangles and let τ be the minimum size of a set of edges meeting every triangle.

**Theorem.** If no triangle has two edges each belonging to at least three triangles, then τ is at most 2ν. Let S be the set of edges lying in at least three triangles, so each triangle has at most one designated edge in S. There is a packing P and a cover C such that, for p represented spines and U the set of spines absent from the packing,
```math
|C| \le 2|P|-\frac{p+\sum_{e\in U}(b(e)-3)}{3},
```
where b(e) is the number of triangles through e. Because every b(e) is at least three, this quantitative estimate implies the first assertion.

## Weighted lemma

Let X be a finite simple graph of maximum degree at most three, with no connected component isomorphic to K3. Let m(X) be its maximum matching size. Then X has an independent set I with
```math
\sum_{v\in I}\left(1+\frac{d_X(v)}3\right) \ge |V(X)|-m(X).
```

For a K4 component, any one vertex contributes 2 and the component order minus matching size is 2. Remove those components and treat the remaining, triangle-free graph separately; the weights in those components are unchanged.

In the remaining graph X, use the Tutte–Berge formula. Among the subsets maximizing the number of odd components of X−A minus |A|, choose one of largest cardinality. Each odd component D of X−A is factor-critical: if D−v has no perfect matching for some v, the Tutte condition fails on the even-order graph D−v, yielding a set U with at least |U|+2 odd components of D−v−U. Adding U and v to A would keep or improve the maximizing objective, while increasing |A|, a contradiction.

Write w(v)=1+d_X(v)/3. On each even component J of X−A, order its vertices uniformly at random and take the vertices earlier than all their neighbors within J. They form an independent set with expected total weight
```math
\sum_{v\in V(J)}\frac{w(v)}{1+d_J(v)} \ge |V(J)|/2.
```
Choose an outcome meeting this bound. An odd singleton has weight at least 1. Any nonsingleton factor-critical component D has minimum degree at least two: a degree-one vertex would be isolated upon removing its only neighbor, so the remaining graph could not have a perfect matching. Write d for the order of D. If d=3, D is a triangle. Some vertex has degree three in the original X, because X has no isolated triangle component. It alone has weight 2. If d=5, the degree bound gives two nonadjacent vertices, of total weight at least 10/3. If d=7 and D has at least four degree-three vertices, two of those vertices are nonadjacent; otherwise they form a K4 component, contrary to connectivity on seven vertices. These two have total weight 4. The number of degree-three vertices is even. If there are none, D is a 7-cycle; use three independent vertices. If there are two, D has eight edges and its complement has thirteen. By Mantel’s theorem, the complement contains a triangle, giving three independent vertices in D. Each has weight at least 5/3. For d at least nine, Brooks’s theorem gives a 3-coloring of D: it is subcubic and is neither a complete graph nor an odd cycle requiring more than three colors. The minimum degree two gives total weight at least 5d/3. Some color class has weight at least 5d/9, which is at least (d+1)/2 for d≥9.

Summing over components of X−A, and taking no vertex of A, yields weight at least (|V(X)|−|A|+q)/2, where q is the number of these odd components. This equals |V(X)|−m(X) by Tutte–Berge, as required.

## Packing and cover

Call a triangle **ordinary** if it contains no designated edge, and put the other triangles into books according to their unique designated edge (the spine). Build X with ordinary triangles as vertices, adjacent when they share a graph edge. An ordinary triangle uses only edges with at most two triangles, so X is subcubic. Three pairwise adjacent ordinary triangles cannot all share one edge. With three different shared edges they have exactly four underlying vertices and form three faces of a K4: if the first two are uvx and uvy, the third must be uxy or vxy. The fourth face must be ordinary too, since every edge of that K4 already lies in one of the first three ordinary triangles. Each K4 edge then lies in exactly two triangles and these four faces constitute an isolated K4 component of X. This verifies the weighted lemma’s hypothesis.

Let I be its independent set, regarded as a packing of ordinary triangles. Put r=|V(X)| and
```math
B=\sum_{v\in I}\bigl(3-d_X(v)\bigr).
```
The ordinary triangles can be covered by at most r−m(X) graph edges: for every matched pair of triangles choose their shared edge; choose one edge for every unmatched triangle. The weighted lemma implies r−m(X)≤2|I|−B/3.

Starting from I choose a maximal extension P using only book pages. Let p be the number of added pages, which lie in distinct books. Every page in an unrepresented book has an edge in common with P, by maximality. It cannot share an edge of S with any packed triangle: the page has only its own spine in S and no triangle in that book is packed. Each edge outside S belongs to at most two triangles, so a packed page can block through its two nonspine edges at most two pages of unrepresented books. An ordinary packed triangle indexed by v blocks at most 3−d_X(v) such pages: every neighbor within X uses a different one of its three edges, and their nonspine degree limits have already been reached on those edges. Consequently, counting witnesses for all unrepresented pages gives
```math
\sum_{e\in U} b(e) \le B+2p .
```
All book pages can be covered by the |S| spines. Let U be the set of unrepresented spines. Since exactly p books are represented, the last inequality gives
```math
|S|\le \frac{5p+B-\sum_{e\in U}(b(e)-3)}{3}.
```
Add the two covers to obtain the required estimate. This works without a bound on the maximum degree, maximum average degree, or number of pages in a book.

## Linear-hypergraph form

The same argument applies to a linear 3-uniform hypergraph, with packings of disjoint hyperedges and covers by vertices. Take the books to be all hyperedges through a vertex of degree at least three, and assume no hyperedge contains two such vertices. If the intersection graph of the remaining hyperedges has no isolated K3 component, the weighted lemma applies. Linearity ensures that different ordinary neighbors consume distinct vertices of an ordinary hyperedge. All other counting and the slack inequality are unchanged. No assertion is made when isolated ordinary triangle components occur.

In the terminology of [Aharoni and Zerbib](https://arxiv.org/abs/1611.07497), this also gives a sufficient condition for their 2-cover versus 2-packing question for triples: the linear hypergraph just described has as vertices the pairs occurring in a triple and as hyperedges the three pairs of each triple. The isolated-K3 check cannot simply be omitted, because an arbitrary triple family need not contain the fourth face of a tetrahedron.

## Boundary and prior work

For an unbounded example, start with a complete bipartite graph K(t,t), and for each original edge add at least five new vertices, each adjacent only to the endpoints of that edge. The original graph is triangle-free; the only triangles are these added pages. Every page has one high-multiplicity edge, original vertex degrees and maximum average degree grow, and the book sizes can be arbitrary. The anti-Gallai graph has an induced claw using a spine and three leg edges from different pages. To keep these features even after ordinary low-degree peeling, take the Cartesian product with another complete bipartite graph K(s,s), s at least nine. Every triangle of a Cartesian product is contained in one factor fiber: a three-step closed sequence cannot change a coordinate exactly once, so it cannot change both coordinates. The new factor has no triangles. Thus triangle multiplicities and the induced anti-Gallai claw in a copy persist, while minimum degree increases by s. The ordinary 5- and 9-cores are now the whole graph and the original spines still form a dense bipartite subgraph of the high-codegree core. This exhibits graphs outside the maximum-degree, at-most-four-pages, and claw-free anti-Gallai sufficient conditions, including the ordinary-core variant of Tsujimura’s theorem.

[Vuong, arXiv:2612.12882](https://arxiv.org/abs/2612.12882) gives a universal 8/3 upper bound, not the factor two conjecture. [Wang, arXiv:2609.13831](https://arxiv.org/abs/2609.13831) uses selected books around a maximum packing; here the book partition consists of all triangles at designated spines and supports may share nonspine edges. [Tsujimura, arXiv:2611.11128v2](https://arxiv.org/abs/2611.11128v2) studies overlap cores under triangle multiplicity at most four, along with further density or core conditions. [Kandasamy, arXiv:2610.15269](https://arxiv.org/abs/2610.15269) treats maximum vertex degree at most ten. The existing repository [mixed-interface and claw-free records](https://github.com/1337isnot1337/solved-conjectures/issues/312#issuecomment-7690901100) make different hypotheses. [Henning, Löwenstein and Rautenbach](https://doi.org/10.1016/j.disc.2012.03.002) study unweighted independence and matching inequalities for subcubic graphs. The proof invokes the standard Tutte–Berge formula, Tutte's perfect matching theorem, Mantel’s theorem and Brooks’s theorem. Searches for one high-multiplicity edge per triangle, disjoint page groups, conflict-graph matchings and overlap-core restrictions did not locate an earlier proof of this exact statement; priority remains uncertain.

## Self-audit

The odd-component argument uses a maximum-cardinality maximizing barrier to rule out all failures of factor-criticality, including disconnected vertex deletions. Degree two makes the weight of every vertex in a nonsingleton odd component at least 5/3. For orders three, five and seven the explicit witnesses cover the gap in averaging; beyond them the inequality is exact at order nine. An exact check of all 11,918 labelled six-vertex subcubic auxiliary graphs with no isolated triangle corroborated the weighted lemma. The ordinary conflict graph retains all adjacencies before selecting P. A different ordinary neighbor consumes a different graph edge, since distinct triangles cannot share two edges; an edge used by two ordinary triangles cannot also support any book page. No repacking or maximality assumption is used on the initial independent set. The weighted cover only uses ordinary-triangle constraints; all other constraints are covered by the spines.
