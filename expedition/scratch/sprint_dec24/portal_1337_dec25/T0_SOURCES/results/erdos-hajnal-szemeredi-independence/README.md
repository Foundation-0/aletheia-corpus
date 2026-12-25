# Erdős–Hajnal–Szemerédi independence-ratio problem

**Lean status:** none in the shared package.

The [1982 question, Problem 2 on page 120](https://users.renyi.hu/~p_erdos/1982-11.pdf#page=4) asks for a graph of order and chromatic number $\aleph_1$ with a uniform positive independence fraction on all finite vertex sets.

**The question is independent of ZFC if ZFC is consistent.** The [CH construction](continuum-tree.md) has an independent set of size at least $(n+1)/3$ on every nonempty finite set of size $n$. The [iteration proof](iteration.md) constructs a model in which every graph of the specified order with a uniform positive independence fraction is countably colorable. Both directions start with the consistency of ZFC.

The [first forcing proof](coloring.md) shows that the Proper Forcing Axiom already implies the negative answer. The [source and proof audit](coloring-audit.md) explains the distinction from the weaker near-linear question discussed under [Erdős 75](https://www.erdosproblems.com/75). These are written proofs without independent review or Lean verification.

## Other set-theoretic hypotheses

If Baire space contains a nonmeager set of size $\aleph_1$, the [Baire tree construction](baire.md) gives both required cardinals and an independent set of size at least $(n+1)/3$ in each nonempty induced subgraph on $n$ vertices. The assumption holds under CH and in some models with larger continuum. Every finite induced subgraph in the construction is a Burling graph. Under the Proper Forcing Axiom the [pseudotree argument](special.md) excludes even graphs whose finite subgraphs merely embed as subgraphs of finite Burling graphs.

The [original tree construction](continuum-tree.md) always gives order the continuum and chromatic number $\aleph_1$. When CH fails this construction has more vertices than the question permits.

## Earlier necessary conditions

A graph of cardinality at most the continuum is countably colorable if its finite subgraphs have bounded vector chromatic number. Finite graphs can have bounded Hall ratio and arbitrarily large vector chromatic number.

The finite separation uses Hall ratio at most $`4+\varepsilon`$ and a vector chromatic lower bound of order $`\sqrt{\log\log n}`$. [Erdős, Hajnal and Szemerédi](https://users.renyi.hu/~p_erdos/1982-11.pdf)

## Proofs

- [The countable-coloring criterion](PROOF.md)
- [Separation of Hall ratio and vector chromatic number](vector-hall.md)
- [Obstructions for finite order-type constructions](order-types.md)
- [Monotone weights on a tree of separators](ordered-weights.md)
- [Ordered repetitions and the graph on free ultrafilters](repetitions.md)

[Scope, attribution and author checks](tree-audit.md) · [Finite tree checks](check_trees.py) · [Finite repetition checks](check_repetitions.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/836) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-hajnal-szemeredi-independence).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific result or proof you used](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-hajnal-szemeredi-independence).

## Prove2Me submissions

- [Countable coloring for graphs injecting into the reals](../../integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_7f/hex_22/Sol_Prove2MeErdosHajnalVectorColoring_finite_vector_bound.lean) · [@N3thunt3r69](https://prove2.me/submissions/b656fa4f-549e-4fa3-b6d9-53e6a88ccd6f) · 2026-12-18

The submitted goal is the countable-coloring theorem under a vector-coloring hypothesis. It covers only part of the independence result.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Hall ratio at most 4+ε with growing vector chromatic number](../../integrations/prove2me/missions/erdos-hajnal-szemeredi-independence/hall-separation.lean) · [Lean proof](../../integrations/mission-proofs/hall_separation.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the finite separation of Hall ratio and vector chromatic number, not the 1982 independence question. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
