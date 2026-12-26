# Sources, proof review and finite checks

[Results](README.md) · [Proofs](PROOF.md) · [Graph Atlas replay](verify.py)

## Scope and prior work

The [original question](https://www.erdosproblems.com/149) attributed
to Erdős and Nešetřil concerns the number of induced matchings needed
to partition the edges of a finite simple graph. We use the parity
refinement in [Cranston, Conjecture 28](https://arxiv.org/pdf/2210.05915#page=20).
The target is integral. The [earlier fractional note](https://github.com/1337isnot1337/solved-conjectures/blob/7ff0b71fdff76603051851ef1cab0ef0fa7549ba/research/erdos-nesetril/README.md)
is background only.

These proofs come from [the clique-weight and extension arguments](https://github.com/1337isnot1337/solved-conjectures/commit/c9a083f46d703eaab3688f51f06bd913b204f259)
and [the third degree reduction](https://github.com/1337isnot1337/solved-conjectures/commit/7ff0b71fdff76603051851ef1cab0ef0fa7549ba)
by Astra worker 5 of batch 42ac63a3e2 for Cinna Davis’s project.
Worker 10 conducted a separate internal mathematical review and wrote
the finite checker on 15 December 2026 UTC.

The [14 December screen](https://github.com/1337isnot1337/solved-conjectures/issues/339#issuecomment-7717287683)
and [research handoff](https://github.com/1337isnot1337/solved-conjectures/blob/7ff0b71fdff76603051851ef1cab0ef0fa7549ba/research/erdos-nesetril/strong-index.md#scope-and-source-check)
record the original search. On 15 December the follow-up covered both
repository branches and issue and PR matches, the survey, direct
preprints, DataCite and OpenAlex records for strong edge coloring,
the strong chromatic index, reciprocal clique inequalities and
Reed-type bounds. General web search was unavailable during that
follow-up. The [large-degree result](https://doi.org/10.5281/zenodo.25149045),
[large Ore-degree result](https://doi.org/10.5281/zenodo.25143307)
and [degree-four result](https://doi.org/10.5281/zenodo.25165048)
are prior claims with degree hypotheses. [Strong clique bounds](https://arxiv.org/abs/2611.38638)
also concern a different question. No earlier matching proof of the
integral size criterion or of the collection of center extensions was
found in this bounded search. No priority claim is made.

## What the size argument assumes

We rely on the reciprocal inequality and its equality condition from
[Peng and Wu, 13 December 2026, Theorem 4](https://zenodo.org/records/25143307/files/main.pdf#page=5).
The PDF checked here has SHA-256
`16056529097d6a62f0f95ebb1cc5fd5cb3049b1ebd743ee10667eecc06164dd1`.
Section 2.1 permits every positive integer degree-sum bound $D$.
Their parameter $n$ equals $D/2$. Consequently their denominator is
$5D^2/8-1-d_H(e)$, with $d_H$ the open degree in the conflict graph.
The large threshold in their Theorem 1 applies to their general
coloring conclusion. Only Theorem 4 enters our proof. We checked the
hypotheses and the translation. We did not independently reproduce
their [integer certificate](https://github.com/zxcipo753/exact-ore-degree-erdos-nesetril-strong-edge-coloring/releases/tag/v1.1.0).
The size conclusions rely on this preprint as stated.

- The strict inequality passes to induced subgraphs. Equality components have all five parts of size $D/4$, so their maximum degree is even and their own edges fit the target budget. Removed edges of the host still act as connectors when the corresponding vertices of the conflict graph are removed.
- For the general clique lemma we checked the change of nondegree under vertex and independent-set deletion, the join identity and the connected-complement case. [Fukasaku, Furuya and Higashitani, Theorem C](https://arxiv.org/pdf/1911.09799#page=3) state the needed bound for critical graphs. A minimal subgraph of unchanged chromatic number in a vertex-critical graph spans every vertex and still has connected complement when the original complement is connected.
- In the peeling argument an excess of at least one vertex implies one unit of parameter slack. A maximal independent set containing a triple spends one color and removes at least three vertices. If no such triple exists the clique of nonneighbors gives the other stopping condition.

## Independent inputs for extending a coloring

These extensions do not use the preprint. We checked the closed
neighborhood counts for edges meeting a center and the equality
obstruction in the odd two-degree step. In the general clique count
the selected exterior vertex maximizes the number of incident clique
edges. A further exterior vertex away from it must see every selected
center. This bounds both the number of further vertices and their
available centers. For even $d\ge4$ the only three-degree case beyond
greedy coloring and [Brooks’ theorem](https://arxiv.org/abs/1401.8023)
has maximum conflict degree $8d-12\ge13$ and clique number at most
$6d-8\le(8d-12)-4$, sufficient for [Cranston and Rabern, Theorem 1](https://arxiv.org/abs/1305.3526).

## Finite checks

With NetworkX 3.7 installed, run the following from the repository root.

```sh
python3 -B results/erdos-nesetril/verify.py
```

The [Graph Atlas](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html)
contains 1,253 graphs through seven vertices. The replay computes
chromatic numbers by enumerating independent color classes, checks
7,518 rational clique inequalities and tests the peeling obstruction
at its limiting parameter when denominators are positive.

For host graphs of maximum degree at least two, the counts of eligible
center sets are 15,370, 24,261 and 12,456 for the one-, two- and
three-degree extensions respectively. The last count includes 93 choices
where every center is isolated. The other 12,363 recover the handoff
count. The recursive clique scan checks all 1,350,538 nonempty cliques
encountered, including 694,273 with no later common neighbor.
These finite instances illustrate the inequalities and are independent
of the written proofs. No external refereeing or Lean verification.
