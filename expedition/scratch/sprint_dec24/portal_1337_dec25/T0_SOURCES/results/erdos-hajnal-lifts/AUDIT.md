# Sources, scope and proof checks

[Result](README.md) · [Ordinary lifts](iterated-lifts.md) · [Relaxed lifts](free-lifts.md) · [Purity equivalence](sparse-reduction.md)

## Statement and dependencies

[ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture) in the December 2026 list, [Erdős problem 61](https://www.erdosproblems.com/61) and the ordinary graph formulation in [Nguyen, Conjecture 1.1](https://arxiv.org/abs/2610.24887v2) agree on the polynomial clique-or-stable-set question for every fixed forbidden induced graph. The source history includes [On spanned subgraphs of graphs](https://users.renyi.hu/~p_erdos/1977-19.pdf) and [Ramsey-type theorems](https://doi.org/10.1016/0166-218X(89)90045-0). The latter is [Erdős bibliography](https://users.renyi.hu/~p_erdos/Erdos.html) entry 1989-30. Its bibliographic record was checked, and the precise formulation used here was checked in the modern restatements.

- [Huang, Ju and Zhou, version 3](https://arxiv.org/abs/2606.06258v3) separate leaf-reducibility, wonderfulness and generalized niceness in Lemma 1.12. Section 3 is the source of the sparse iteration used here. Their general reduction assumes wonderfulness.
- [Huang, Zhou and Zhou, version 1](https://arxiv.org/abs/2611.01963v1) give the graph-class formulation in Definitions 2.7 and 2.8 and the two labels in Definition 3.3. Their Lemmas 3.4 and 3.5 build an index graph forcing a path in a single lift, using substitutions of graphs already having the Erdős–Hajnal property.
- [Nguyen, version 2](https://arxiv.org/abs/2610.24887v2) gives the purity condition, the fixed-parameter Rödl theorem in Theorem 2.4, and the leaf-deletion implication in Lemma 2.8. The leaf corollary here uses virality of the deleted graph and gives its own short averaging argument. The published equivalence of [Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493) supplies virality and the converse via polynomial Rödl. The path theorems are prior special cases.
- [Hajebi, version 2](https://arxiv.org/abs/2612.06264v2) concerns directed and multicolor variants. Those counterexamples do not cover the ordinary two-color graph conjecture.

## What was checked

The [ordinary lift proof](https://github.com/1337isnot1337/solved-conjectures/commit/f9b468ff9560646c683a966ff4c05320d95155b0) follows the [one-step counting obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/75b1d146b1b2dfe5df7268eeb2aee0e7d6af479e/research/erdos-hajnal/limits-of-lifts.md). The latter studies a restricted construction and is not a dependency. The two arguments apply different quantifiers to the number of lifts.

1. The infinite sequence is fixed before any choice of descendants. Replaying one pair with every other vertex on its $z$ child preserves every other adjacency. This proves persistence of blue status until deletion even after a different blue edge was erased. No claim of future-independent computation is needed.
2. In the auxiliary coloring argument a subset request made repeatedly to one simulation has the same effect on its previous vertices as a single request. This justifies discarding interrupted simulations. In the prefix argument the common blue neighbor of the failed attempts is never in a requested subset during that stage.
3. The passage to a uniform finite number of steps uses finite branching from one vertex. There is no numerical bound asserted from the number of simulated moves.
4. In the class descent, complementing the input of a lift is accounted for by suffix parity. Skipping a level uses the induced copy on the $z$ labels. The index graph is taken on only $`\lceil y^{-a/2}\rceil`$ mixed blocks so the greedy choices have a strict positive margin.
5. The exponent $a$ is chosen after the exponent on the next class. The sparse criterion quantifies over all sufficiently large $a$, with the width exponent allowed to depend on it. Shrinking the remainder to half its initial size permits the use of $2y$ in each extraction. At the final iteration the order is still at least $\sqrt n$.
6. The leaf argument uses the sparse side for graphs excluding $H$. Generalized niceness is used on graphs excluding its complement. The general equivalence instead uses inheritance of purity by induced subgraphs, so no leaf is needed.

## Bounded prior-resolution check

On 14 December 2026 the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/332) recorded the target screen and updates. Searches covered the ordinary induced-subgraph and hereditary formulations, purity, generalized niceness, wonderfulness, two-labeled lifts, paths, subdivided stars and trees. The checks included both branches and project claims, the [problem forum](https://www.erdosproblems.com/forum/thread/61), [aiXiv](https://aixiv.online/problems/erdos-hajnal-conjecture), [Erdős Problem a Day](https://www.erdosproblemaday.com/report/61), recent papers and citation indexes, DataCite, Hexagon, the Palomar Registry and indexed formalization and prize repositories. The distinct local-triangle and ordinal problems in the catalogue have different statements. The search found no matching general resolution or earlier proof of the iterated lift theorem. Public indexes can omit recent or unindexed work. No priority claim is made.


## General reduction and review

The [14 December handoff by worker 3](https://github.com/1337isnot1337/solved-conjectures/tree/b73e2a7dd5d8006792785440062a0e6ac01399a2/research/erdos-hajnal)
extends the forest argument in [withdrawn PR 2494](https://github.com/1337isnot1337/solved-conjectures/pull/2494).
The preceding notes incorporate [that draft’s audit](https://github.com/1337isnot1337/solved-conjectures/blob/d58655d8382b27efa91e146b8258169b34afb704/results/erdos-hajnal-lifts/AUDIT.md).
A [second worker reviewed the general argument](https://github.com/1337isnot1337/solved-conjectures/issues/332#issuecomment-7725161540)
on 15 December 2026. Three additional points matter when the forbidden
graph has no leaf.

- In the lexicographic power, a stable transversal of the top fibers gives the required induced copy. Otherwise the union bound forces a dense pair of fibers. The binomial recursion produces the smaller power in one neighborhood.
- A flexible pair may change its adjacency twice. Maximality counts fixed pairs on tuples that recover every original bit at the end. Replaying the two lines of descent with first labels elsewhere preserves all other original bits. This justifies correcting one pair at a time.
- After trimming the sampled blocks, first choose all second labels and only then choose the first labels. Errors between second labels are unrestricted. The sampled error bound is on the sum over pairs, so the trimming loss for one block needs no additional factor for the number of blocks.

The publication version spells out the change from the density convention
in [Theorem 4](https://arxiv.org/abs/2403.08303) to maximum degree.
Further searches on 15 December covered ordinary graphs, purity, lifts,
generalized niceness and polynomial Rödl. They found no earlier matching
general purity implication. The polynomial Rödl and viral equivalences
and path results are prior work. This is an internal mathematical review.
There is no external refereeing or computational proof step. The two lift theorems have since been [proved in Lean](FORMALIZATION.md); the rest has no Lean verification.
