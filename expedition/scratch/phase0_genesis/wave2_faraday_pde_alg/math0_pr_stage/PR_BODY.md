> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.

This study classifies connected Cayley graphs of finite abelian groups with nonzero first integral cohomology after filling every triangle. If each edge has augmented Forman curvature at least -1, the graph is a cycle blow-up, the square of a cycle or the 3 by 3 rook graph.

## Proof

`FCH.classification` starts with an integer assignment to oriented edges that adds along triangles but cannot come from differences of vertex values. It uses an auxiliary field of characteristic zero with the root property `FCH.HasRoots`. The proof derives character separation from this hypothesis.

The converse proofs give ranks 1, 1 and 4, with minimum curvatures 0, -1 and -1 respectively. Lowering the bound to -2 admits the cube, which has rank 5.

## Verification

Lean 4.37.1 compiled all 173 theorems with warnings treated as errors. The module uses only `Init` and passed `leanchecker --fresh`. The axiom check found only `propext`, `Classical.choice` and `Quot.sound`.

The Python verifier checked 85,735 connected cases across 30 abelian and 8 dihedral groups. Of the 6,973 cases meeting the bound, 707 had positive first Betti number. All three Python runs produced identical output. The [study README](studies/forman-abelian-cayley-homology/README.md) gives the commands and counts by family.
