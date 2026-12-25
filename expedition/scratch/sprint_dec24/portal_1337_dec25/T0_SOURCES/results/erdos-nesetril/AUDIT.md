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

## Degree five

OpenAI Codex and Cinna Davis, 25 December 2026

The degree-five result concerns every finite simple graph of maximum
degree at most five, including disconnected graphs. It gives **31
colors**. For maximum degree exactly five this is the integer part
of the 1985 bound in https://www.erdosproblems.com/149. The odd-degree
refinement asks for 29. The new proof uses no component-size hypothesis
and does not use the reciprocal inequality in the earlier proofs.

The first construction adapts the critical partitions of Liu, Wang and
Shao, https://arxiv.org/pdf/2612.33441v1, pages 3–6. Their theorem
establishes the case of degree four. We prove the list version used
here from scratch. The changes are the reserved independent set,
a charge for visits to that set and a bound on excess visit weight
using capped subtree weights. The finite computation then chooses
which edges to give the reserved color before applying the list lemma.

### Review and reproducibility

The reviewed research version is
https://github.com/1337isnot1337/solved-conjectures/blob/a97a349fa7bf8fed876078a388e25ec43ed6bb3c/research/erdos-nesetril/degree-five-31.md.
Separate Codex agents audited the list criterion, the enumeration and
the overlap checker. A further Codex agent read the entire written proof
alongside both programs. The resulting clarifications specify the
family of models and explain how path labels change between records.
These were internal mathematical and source reviews.

GCC 13.3 and Clang 17.0.6 with undefined-behavior traps produced
identical model streams and identical checker output. Each run used
3,234 records, 168 representatives and 121,824,915 overlap nodes.
The five exceptional models gave 46 loss vectors and 17 incident
profiles. The maximum scaled profile sum was 1,159,446 against a limit
of 1,250,000. Lowering that limit to 1,000,000 in a separate run
of the profile test produced the expected failure.

The proof requires both programs. The commands, rounding directions
and search coverage arguments are in
https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nesetril/degree-five-31.md.
The SHA-256 digests of the reviewed files are

```text
d022246de158b7675d0f5d792e75ac363a89ceb057042cd8b271c7540e838efa  enumerate_31.cpp
66ad515fea19aa25c3ff9023143ea9db98951f98cc6dfd305cce3d04a887a3fd  check_overlap.cpp
```

### Scope of the search on 25 December 2026

The exact question checked was whether 31 colors suffice without
structural or size hypotheses at maximum degree five. We searched
for the strong chromatic index, strong edge coloring and colouring,
Erdős 149, Erdős–Nešetřil, and degree-five and 31-color variants.
We checked the two repository branches and issue and pull request
history. The earlier component and deletion arguments are at
https://github.com/1337isnot1337/solved-conjectures/pull/2567.
The degree-five theorem belongs to the same partial result.

The original question and discussion are at
https://www.erdosproblems.com/149 and
https://www.erdosproblems.com/forum/thread/149.
The parity distinction is also explained at
https://mathworld.wolfram.com/Erdos-NesetrilConjecture.html.
The explicit general result at https://doi.org/10.5281/zenodo.25408224
gives 36 at five. The degree-four theorem cited above and the
large-degree result at https://arxiv.org/abs/2612.29989 do not cover
degree five. This argument does not assume either theorem.

Searches included arXiv, DataCite, OpenAlex, the Hexagon and Palomar
registries, the OpenAI manuscript index, Prove2Me, Formalpedia,
formal-conjectures, Mathlib, the Omega Institute tracker, Principia Math,
Lee Marshall’s releases, personal repositories, the Justin Sun Prize
tracker and indexed results on other forums and registries. The
Graph Theory AI attempts at
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/main/attacks_opg/strong_edge_colouring_conjecture
and
https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/main/attacks_retry/strong_edge_colouring_conjecture
concern special families of blow-ups. The objection at
https://github.com/lefttosolve2/open-math-agents/issues/164855
concerns a formal statement requiring colors on nonedges of an
edgeless graph. Here only actual edges receive colors.

The search was bounded. Some large repository file listings were
truncated. The Conjectures.io results connection timed out, the
ULAM problem-specific PDF returned 404, and Semantic Scholar limited
the repeat request. We found no earlier proof of this degree-five
statement in the material checked. No priority claim is made.
