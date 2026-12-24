# Edge edits of the 41-vertex example and a general obstruction

Here a free set contains no inclusion-maximal clique of order at least two in the ambient graph. Write β for its maximum size. All computations below concern restricted results for [Erdős #151](https://www.erdosproblems.com/151).

## Equality and edit sensitivity

In the prior 41-vertex graph the unique triangle is {10,17,34}. All edges outside this triangle are maximal. Fix any proper subset P of that triangle as the trace of a free set. Delete the whole triangle and every neighbor of P. The remaining selected vertices must form an independent set, and any such set works. The following table lists the maximum total size and the number attaining it. The script `equality.py` counts by partitioning independent sets according to whether they include the least remaining vertex, discarding a branch only if its optimum is smaller.

| P | maximum | count |
|---|---:|---:|
| ∅ | 10 | 2057 |
| 10 | 10 | 366 |
| 17 | 10 | 918 |
| 34 | 10 | 1111 |
| 10,17 | 10 | 159 |
| 10,34 | 10 | 116 |
| 17,34 | 10 | 373 |

Thus allowing the three pairs of the triangle increases the number of optimum sets from 4,452 to 5,100 without increasing their size. The two-vertex traces each allow only eight vertices outside the triangle. Hence τ=31. The prior report documents H(41)=10 via the Ramsey bounds.

Now toggle any one or any two distinct unordered vertex pairs. The counts below are over labeled graphs at the specified edit distances.

| additions | deletions | β=10 | β=11 | β=12 |
|---:|---:|---:|---:|---:|
| 1 | 0 | 36 | 608 | 0 |
| 0 | 1 | 25 | 151 | 0 |
| 2 | 0 | 603 | 56531 | 149912 |
| 1 | 1 | 943 | 68413 | 43988 |
| 0 | 2 | 292 | 12997 | 2111 |

In all 820 single edits and 335,790 double edits even α is at least 10. The full distribution by α, β and triangle count is in `edit.tsv`. For additions alone the original neighborhoods of degree ten also suffice for β.

The algorithm in `edit.cpp` starts from the first 41 rows and columns of the prior Exoo seed and inserts {17,34}. Let R be the endpoints of this edge and of the toggled pairs, so |R|≤6. Every triangle has at least two vertices in R because each edge with an endpoint outside R is unchanged from the triangle-free seed. Thus an edge between outsiders is a maximal clique. For each selected subset of R, reject it if it contains a maximal clique of order at least two. Exclude an outsider if it completes a nonempty subset of the selection to a maximal clique. Both tests use empty common neighborhood in the whole graph, and the masks are propagated to all supersets. The residual problem is independence among the remaining outsiders. For α, require an independent root subset and exclude all its neighbors. The cached independence recursion branches on including or omitting a vertex. If its degree is at most one, some optimum includes it, by exchange with its sole possible neighbor. Cache hits require identical vertex masks.

## Arbitrary order

**Claim.** Suppose every triangle of a finite simple graph has at least two vertices in a set R of at most ten vertices. Then there exists a triangle-free spanning subgraph with an edge in each maximal clique of order at least two. In particular β≥H(n).

Write J=G[R]. If J is 4-colorable, map the four colors to four vertices of a pentagon, and map all outsiders to its fifth vertex. Every triangle maps injectively to three vertices. Retain edges mapped to pentagon sides and all edges lying in no triangle. The pentagon and its complement are triangle-free, so every triangle has both a retained and a discarded edge. This suffices for every maximal clique.

For the remaining J, the finite computation below obtains a triangle-free T⊆J with the following two properties.

1. Every maximal clique of J with at least two vertices contains an edge of T.
2. For each U⊆R there exists an independent set of T[U] meeting every maximal clique of J[U] that contains no T-edge, including singleton maximal cliques.

Keep T, all edges between outsiders, and, for each outsider x, the edges to one such independent set for U=N(x)∩R. A triangle using x would have to contain two adjacent members of that independent set. A maximal clique inside R stays maximal in J. A maximal clique meeting exactly one outsider x and at least one root has root trace maximal in J[U], hence is hit. A clique with two outsiders can only be an edge and is retained. Taking an independent set of the resulting triangle-free graph proves the bound.

In `support.cpp`, start with the empty graph and extend each previous graph in every way by a new vertex of minimum degree. Every graph occurs by deleting a minimum-degree vertex and reversing this operation, up to isomorphism. The degree signatures only accelerate comparisons. A candidate is discarded as a duplicate only after an explicit adjacency-preserving bijection has been found. The coloring recursion tests proper colorings with up to four colors. On the remaining graphs, `choose_edges` adds an edge to each still-unhit maximal clique, rejecting any addition that creates a triangle. Its cutoff can produce an unresolved case, never an acceptance.

For a clique Q let C(Q) be its common open neighborhood in J. The routine `good` first checks that no T-edge-free clique Q of size at least two has C(Q) empty. Every U in which such a Q is maximal is exactly of the form Q∪S with S⊆R∖(Q∪C(Q)). For each such U collect all T-edge-free nontrivial cliques of J[U] maximal there, testing containment in U and disjointness of C(Q) from U. The routine `cover` chooses one vertex of each unhit clique, blocking its T-neighbors. Zero or one required clique always succeeds. Every singleton maximal clique is an isolated vertex of J[U], hence isolated in T[U]. All such vertices can be added to the selected independent set at the end, which justifies omitting them from `good`. Each U needs to be processed only once because the list of required cliques depends on U alone. At order nine the census is 274,668 graphs, 243,791 handled by coloring and 30,877 by the second construction. At order ten there are 12,005,168 graphs, 9,965,456 handled by coloring and 2,039,712 by the second construction. Both orders and all lower orders have zero unresolved cases, as shown in `support.tsv`.

**Consequences.** Any alteration of edges entirely within R in a triangle-free graph satisfies the claim. More generally, split triangles into components by the transitive closure of sharing an edge. In the graph consisting only of the edges of one component, every triangle belongs to that component. Its edges have a vertex cover of size at most ten exactly when such a root set exists there. If every component has such a cover, apply the claim separately, take the union of the certificates and add the edges in no triangle. No triangle can survive since each belongs wholly to one component and edge sets of components are disjoint. Every maximal clique of order at least three lies in one component because its triangles are joined by changing one vertex at a time. Its maximality persists in that component.

These results do not guarantee a suitable cover in every graph. No full resolution follows.

## Eight arbitrary insertions

Start with any triangle-free graph, delete any edges, and insert a set B of at most eight new edges. The resulting graph satisfies #151. Equivalently, every counterexample needs at least nine edge deletions to become triangle-free. This includes all graphs at edit distance at most seven from the prior equality graph.

Indeed, call the surviving original edges old. If B is triangle-free, color old edges blue and B red. There is no monochromatic triangle, so keeping the red edges and all edges in no triangle suffices. If B has at most ten endpoints, every triangle has at least two vertices among these endpoints and the computation above applies.

Otherwise let xyz be a triangle in B and put D=B∖{xy,xz,yz}. Then D has at most five edges with at least eight distinct endpoints outside {x,y,z}. In particular it is acyclic, since a cycle of length ℓ would allow at most ℓ+2(5−ℓ)≤7 endpoints in total. It meets at most two vertices of the triangle, and if it meets two, D must be a matching. Relabel so that z is untouched, and if only one vertex is touched, it is x.

Initially color old edges and xy blue, all other edges red. No red triangle survives, because D is acyclic and z has no incident D-edge. All blue triangles use xy and a common old neighbor c of x and y. Write C for these common neighbors, disjoint from {x,y,z}. Bipartition the forest D and, for every c in C, recolor yc red if c is in the part containing x and xc red otherwise. Include isolated vertices when bipartitioning. This leaves no blue triangle.

A new red triangle cannot contain both x and y. Two newly red edges with the same endpoint cannot complete a red triangle, because their other endpoints lie in the same part and a red edge between them would belong to D. For one newly red edge xc, a red triangle xcd would require xd,dc in D since z has no D-edge. Then c and x would lie in the same part, contrary to the choice of xc. For a newly red edge yc, such a D-path starting at y is impossible since y has no D-edge or D is a matching. This completes the coloring argument.

## Reproduction

Run `timeout -k 5 420 bash replay.sh` here. The scripts use the prior files `../../full_solve_151/exoo46.txt` and `../../full_solve_151/tight-41.json`. The order-ten run used about 2.5 GiB of peak resident memory. The reference run used six OpenMP threads for the per-graph tests. No prior circulant search is repeated.
