# Paired spanning linkage in wide independent blow-ups

15 December 2026. A scoped consequence of the [independent-fibre Hamilton-connectedness theorem](INDEPENDENT-FIBRE-HAMILTON.md), for [Chvátal's toughness conjecture #390](https://github.com/1337isnot1337/solved-conjectures/issues/390). Written self-audit and bounded replay; no independent mathematical review, Lean verification, or priority claim.

## Statement

Let X be an independent blow-up of a finite simple quotient J with at least two vertices. The fibre at v has b(v) vertices; write m for the least b(v). Between two adjacent fibres all joins are present in X. Let Y be obtained from X by deleting a set of edges of maximum degree d, a global missing-edge bound per clone. Let p≥1 and put q=m−2(p−1). If
```math
q\ge 4d+2,\qquad \tau(X)\ge \frac{2m}{q-1},
```
then for any p prescribed pairs of distinct vertices, with all 2p terminals distinct, Y has pairwise vertex-disjoint paths joining the prescribed pairs whose union spans Y. Any one pair can be designated in advance as the last; all other paths can be chosen induced. The toughness condition is on the complete scaffold; the same bound on Y would suffice since adding edges cannot lower toughness.

In particular, without missing joins, 4-toughness of X suffices if m≥4p−2. This is not a statement about arbitrary tough graphs or about a partition into spanning induced paths.

## Route all but the designated pair

Reserve every terminal before routing. Assign each of the first p−1 pairs one of the following quotient walks, before choosing internal clones.

- For different nonadjacent quotient vertices, use a shortest quotient path. It is induced in J and visits each fibre at most once. From the first terminal, choose a free clone adjacent to the preceding clone at each internal step, requiring adjacency to the last terminal as well at the last internal step.
- For adjacent quotient vertices, use the prescribed edge if present in Y. If it is missing, use three edges alternating between these two fibres. Choose a free clone on the terminal's opposite side adjacent to the initial terminal; then choose a free clone on the first side adjacent to both that selected clone and the final terminal. The only possible chord is the missing edge between the terminals, since the two fibres are independent.
- For endpoints in a common fibre, use a free common neighbor in any one of its adjacent fibres. The two ends are nonadjacent. There is a neighboring fibre because the toughness hypothesis ensures the scaffold is connected.

No walk uses more than two occurrences of any fibre. All reserved terminals and all eventual internal allocations together occupy at most 2(p−1)+2 clones in any fibre; the last two are the terminals of the designated pair. Immediately before any internal assignment there is at least one unassigned occurrence in that fibre, so the number of free choices is at least m−2(p−1)−1=q−1. At most 2d choices can fail the one or two required adjacencies, so a choice always exists. The shortest-path lifts have no chord because the scaffold lacks all nonconsecutive joins along those quotient paths. This proves disjointness and induces each of the first p−1 paths in Y. The designated terminals have not been used.

## Toughness left for the last pair

Remove the routed paths. The remaining scaffold X' has the same quotient and sizes b'(v)≥b(v)−2(p−1)≥(q/m)b(v). All fibres have at least q vertices. To check toughness of X', it suffices to consider cuts deleting whole fibres. Indeed, for a cut let D be the set of wholly deleted fibres. The surviving clones in each nonsingleton quotient component of J−D remain connected through complete joins, and surviving clones at isolated quotient vertices form singleton components. Restoring partial deletions preserves the first count and only increases the second, while reducing the cut size. Thus if a partial cut has at least two components, its full-fibre subcut has at least as many.

For any full-fibre cut D leaving at least two components in X', deleting D in X leaves at least as many. Its deletion cost in X' is at least q/m times its deletion cost in X. Consequently
```math
\tau(X')\ge \frac{q}{m}\tau(X)\ge \frac{2q}{q-1}.
```
The independent-fibre theorem now gives a spanning path in X' with the designated ends, since the actual minimum fibre size is at least q. Its quotient sequence can be lifted in Y' instead, applying the earlier matching repair on the original fibre positions: after the end clones are fixed, a free position or free clone has at most 2d forbidden partners, and there are at least q−2≥4d free positions even if both ends share a fibre. That repair only needs the Euler sequence and the missing-degree bound, not toughness of Y'. The resulting last path spans exactly the residual vertices and completes the linkage.

## A linear width obstruction

For integer m≥2 take J to be two cliques each with N≥m private vertices, sharing just one vertex z. Give every fibre size m and delete no edges. The resulting graph has toughness exactly m/2. If some z-clone and at least one private clone survive, the survivors are connected. If only z-clones survive the ratio is at least 2N≥m/2. If z is wholly deleted and neither private side is reduced to a single nonempty fibre, there are at most two components. If any private side has just one surviving fibre, the deletion cost including z is at least Nm, and there are at most 2m components, giving the same bound. Deleting just the z-fibre leaves two components and realizes m/2.

Pair up 2 floor(m/2) designated clones of z internally as terminal pairs. Add m−2 floor(m/2)+1 pairs joining one private side to the other. Their terminals are all outside z, so each of these pairs needs an unused z-clone. There is one fewer than required. This gives a failed linkage with ceil(m/2)+1 pairs, even without a spanning requirement. The example can have arbitrarily high toughness as m increases; it shows why some width condition is needed for this stronger paired conclusion. It is not a counterexample to Hamiltonicity or to Chvátal's conjecture.

## Attribution

The paired disjoint path-cover setting is established; see work on [cubes of connected graphs](https://www.sciencedirect.com/science/article/pii/S0166218X1630511X) and [restricted hypercube-like graphs](https://www.sciencedirect.com/science/article/pii/S0166218X16030354). [Ekstein–Teska](https://doi.org/10.7151/dmgt.2527) treat Hamiltonian properties of generalized lexicographic products with a path as base. The transfer here specifically uses per-fibre retention of toughness, the preceding Euler construction, and the matching repair. These comparisons do not certify priority. The [replay](check_paired_fibre_linkage.js) checks the route cases, fiber quotas, residual cut inequality, and the separator obstruction on finite fixtures.
