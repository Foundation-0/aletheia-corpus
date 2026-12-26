# Mobile general position complexity

**Solved.** The mobile general position threshold problem is PSPACE-complete even on diameter-two graphs with a majority of universal vertices. Checking a supplied initial configuration, and the variant where every robot must visit every vertex, are PSPACE-complete on the same family.

The reduction converts proper four-colouring reachability to covering a clique-reconfiguration component. A bank of universal vertices forces the mobile configurations to be cliques and implements the necessary addition/removal moves.

[Proof](PROOF.md) · [Literature and verification audit](AUDIT.md) · [Exact move checker](verify.py) · [Exact formula on three-layer cones](CONE.md)

**Lean status:** partial. [`MobileGPComplexity.lean`](../../lean/Conjectures/MobileGPComplexity.lean) proves that the reduction is correct in both directions for all four variants, and the structure of the host graph, using only the standard axioms. The complexity-class statements are not in the shared package. See the [formalization scope](FORMALIZATION.md).

## External Lean proof of the mission goal

[Threshold, prescribed start and completely mobile variants](../../integrations/prove2me/missions/mobile-general-position-complexity/goal.lean) · [Lean proof](../../integrations/mission-proofs/mobile_cover_complexity.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This covers PSPACE-completeness in the standard sense, for Turing machines with polynomial space and polynomial-time many-one reductions from every PSPACE language, of the threshold, prescribed-start and completely mobile variants, on encodings of diameter-two graphs in which more than half of the vertices are universal. PSPACE membership for other graphs, the completely mobile variant with a supplied initial set and the [three-layer cone](CONE.md) result are not part of the statement. The Lean proof uses the same kind of host graph, but it encodes Turing machine computations directly instead of citing the hardness of four-colouring reachability. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
