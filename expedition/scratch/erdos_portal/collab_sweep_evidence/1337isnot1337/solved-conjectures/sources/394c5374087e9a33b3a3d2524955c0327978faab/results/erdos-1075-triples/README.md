# Erdős’s jump problem for triples

**Partial result with a computer-assisted proof.** We exclude a class of approximate constructions for the first possible jump of 3-uniform hypergraphs. The jump question at $`2/9`$ remains open.

**Lean status:** none.

Give the vertices nonnegative weights of total three and sum the products along edges. A single edge has maximum one. Call a graph a minimal witness when its maximum exceeds one and deleting any vertex brings the maximum down to at most one.

A [family of examples at one](THREE.md) arranges its vertices in three-color rows. It covers every vertex pair, allows any number of rows and attains one at every weighting constant within each row and of total three. This leaves room to change the relative sizes of the rows at no cost. Could a small perturbation produce minimal witnesses of increasing size?

**Uniform separation.** Take any minimal witness with more than eight vertices and any maximizing weighting. Draw three rows independently from any distribution on ordered vertex triples. After removing exact repeats, check that the rows are disjoint and contain the prescribed edges of the construction. Two quantities cannot both approach zero.

* The probability of failing this three-row test.
* The sum over vertices of the absolute differences between their maximizing weights and their probabilities of belonging to one sampled row.

The [proof](PROOF.md) gives a positive absolute lower bound on the sum. This allows altered edges and arbitrarily many rows. We do not know whether an arbitrary obstruction to the jump would admit such an approximation.

## Proofs and verification

- [Original row construction and link inequality](THREE.md) and [quantitative link classification](links.md).
- [Uniform separation theorem](PROOF.md), including rows with no lower bound on their mass.
- [Concentration theorem](radial.md) for arbitrary minimal witnesses and [the eight-vertex reduction](two.md) for two equally weighted rows.
- [Local polynomial inequality](LOCAL.md) for simultaneous extensions of an exact copy on at least three rows.
- [Sources, verification commands, attribution and limitations](REVIEW.md).

The [four-uniform disproof](../erdos-1075-uniformity-four/) and [non-jump below four ninths](../liu-mubayi-nonjump/) address different statements. No independent mathematical review or external refereeing is claimed here.

OpenAI Codex developed the continuation under Cinna Davis's direction. The earlier repository construction is credited in the [audit](REVIEW.md).
