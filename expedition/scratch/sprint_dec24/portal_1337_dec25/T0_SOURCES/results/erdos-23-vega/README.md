# Erdős's triangle-free bipartization conjecture

**Partial results.** The weighted $`N^2/25`$ deletion bound holds on each of the following classes. Here $N$ denotes total vertex mass and edges have product weights. The unrestricted [Erdős Problem 23](https://www.erdosproblems.com/23) remains open. None of these results is counted as a solution of that conjecture. There is no external referee report.

**Lean status:** none in the shared package.

## Three-colourable graphs

Every properly three-colourable triangle-free graph satisfies the bound, with no assumptions on the sizes of the colour classes or the degrees between them. A balanced five-cycle attains equality. The proof uses a finite certificate with exact arithmetic and has author checks only.

- [Proof of the three-colour theorem](THREE-COLOURS.md)
- [Switching estimates](THREE-COLOUR-IMBALANCE-MOMENTS.md)
- [Sources and checks](THREE-COLOUR-AUDIT.md)
- [Standalone verifier](check_three_colours.py) and [certificate](three_colours.json)

## Three dominating vertices

A triangle-free graph with a dominating set of size at most three also satisfies the sharp bound, as does every homomorphic preimage. This includes four-chromatic graphs. The proof applies the three-colour result to a subgraph and uses three link inequalities to control the remaining edges. It has author checks only.

- [Proof and checks of the domination theorem](DOMINATION-THREE.md)

## A large independent set

The deletion bound holds whenever an independent set carries at least half the weight. This includes every ordinary triangle-free graph with a vertex adjacent to at least half the vertices. No colouring of the remaining graph is required.

A separate result concerns the weights that maximize the minimum loss on a fixed graph. If that maximum exceeds the conjectured bound, every independent set has strictly less than 47 percent of the mass **at those weights**. The two proofs use exact five-draw certificates and have author checks only.

- [Half-weight theorem](LARGE-INDEPENDENT-SET.md), [verifier](check_large.py) and [data](large_independent_set.json)
- [Cap at maximizing weights](INDEPENDENCE.md), [shared enumeration and verifier](check_independence.py) and [data](independence.json)
- [Sources and audit](INDEPENDENCE-AUDIT.md)

## Vega templates

The bound holds on every Vega template and all homomorphic preimages, for all template orders and arbitrary nonnegative vertex weights. For total mass one and edge mass at most $`4/25`$, the uniform bound is $`399/10000`$.

- [Written proof](PROOF.md)
- [Independent AI review and sources for the Vega theorem](REVIEW.md)
- [Exact rational arithmetic checks](verify.py)

## External Lean proof of a mission statement

[Improved bound at edge mass at most 4/25](../../integrations/prove2me/missions/erdos-23-vega/sparse-improvement.lean) · [Lean proof](../../integrations/mission-proofs/sparse_improvement.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is one bound in a sparse regime for graphs that map to the ordered Vega-type templates, not Erdős Problem 23. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
