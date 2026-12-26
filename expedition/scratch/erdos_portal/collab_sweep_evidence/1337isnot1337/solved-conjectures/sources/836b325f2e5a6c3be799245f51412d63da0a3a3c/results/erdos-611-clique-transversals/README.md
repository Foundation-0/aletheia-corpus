# Bollobás–Erdős–Tuza conjecture and Erdős #611

**Lean status:** full. For every fixed c strictly between zero and one some graphs require a linear number of vertices to meet their maximal cliques even when each such clique has size at least c times the graph order. The construction works for every sufficiently large order. The threshold has linear order, with its leading constant open. The earlier bounds for special graph classes remain separate. [Lean source](../../lean/Conjectures/Erdos611AllCliques.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos611allcliques)

**Both questions of [Erdős #611](https://www.erdosproblems.com/611).** In a graph $`G`$ let $`q(G)`$ be the smallest size of a maximal clique and $`T(G)`$ the fewest vertices meeting every maximal clique. Here maximality is by inclusion. For every fixed $`0<c<1`$ the following hold.

1. **A sublinear transversal need not exist.** For every sufficiently large $`n`$ there is an $`n`$-vertex graph with $`q(G)\ge cn`$ and $`T(G)\ge\delta_c n`$ for a constant $`\delta_c>0`$.
2. **The threshold is linear.** The least $`k_c(n)`$ such that $`q(G)\ge k_c(n)`$ always forces $`T(G)<(1-c)n`$ satisfies $`k_c(n)=\Theta_c(n)`$. The leading constant is left open.

The proofs work in the complement, where maximal cliques become maximal independent sets. The first result disproves the Bollobás–Erdős–Tuza conjecture and its stronger large-set form, [Cooper–Hollars Conjectures 1.1 and 7.2](https://arxiv.org/abs/2607.15486v1). The second answers [Tuza’s Problem 78](https://www.brics.dk/LS/01/1/BRICS-LS-01-1.pdf#page=37) negatively for every sublinear threshold. Neither addresses the separate question about sets of **maximum** cardinality.

## Reading the proof

1. [The counterexample](LINEAR-TRANSVERSALS.md) uses a grid to place many graphs on the same vertices. Each placement still induces exactly the intended blocks. This allows a simultaneous choice of permutations that defeats every small proposed transversal.
2. [The probability lemma](PIN-PROBABILITY.md) supplies the blocks. The [forest construction](PHASE-SEED.md) already makes a random transversal unlikely. One use of the grid improves that probability enough to make the final union bound work.
3. [The threshold argument](THRESHOLD.md) uses just the first theorem, including its bounded number of independent parts. It arranges copies on a fixed hypergraph so that every dense vertex set contains a maximal independent set.
4. [Sources, review and finite checks](LINEAR-REVIEW.md) give the dependencies on [21ybv](https://doi.org/10.5281/zenodo.24820859) and [Fischer et al.](https://people.csail.mit.edu/ronitt/papers/genmon.pdf#page=6), the literature search and the [checker](check_linear_transversals.py). The proofs have received author-side review. They have no independent mathematical review or Lean verification.

## Intermediate bound

[The earlier induced-matching proof](TWO-MEASURES.md) gives a lower bound exceeding $`n`$ divided by any fixed iterate of the logarithm. This already refutes both estimates in [21ybv’s Question 11.1](https://zenodo.org/records/24820859/files/erdos611_progress.pdf#page=36). [Source comparison](PHASE-AUDIT.md) · [Finite checks](check_phase_construction.py)

## Earlier bounds

For every fixed $`0<c<1`$ and every sufficiently large $`n`$, there is an $`n`$-vertex graph in which every maximal independent set has at least $`cn`$ vertices and any set meeting them all has size at least
```math
n\exp\!\left(-O_c\!\left(\sqrt{\log n\,\log\log n}\right)\right).
```
Thus no fixed power saving is possible. A second theorem gives a transversal of size $`O_{c,s,t}(n/\log\log n)`$ for all maximal independent sets of size at least $`cn`$ in every induced-$`K_{s,t}`$-free graph. Taking complements gives the clique formulation of Erdős Problem 611. [Original problem](https://www.erdosproblems.com/611) · [Cooper and Hollars](https://arxiv.org/abs/2607.15486)

- [Recursive lower bound and interpolation to every order](PROOF.md)
- [Labelled base graph and its exact transversal number](BASE.md)
- [Upper limit for this recursive construction](RECURSION-LIMIT.md)
- [Induced-biclique upper bound and its growing-biclique consequence](INDUCED-BICLIQUES.md)
- [Earlier random lower bound and bounded modular width](../../docs/bollobas-erdos-tuza-research.md)
- [Independent review of the earlier results, primary sources and reproducible checks](AUDIT.md)

If you use these results, please credit the problem authors and Cinna Davis’s proof, cite [the project](https://itsdavis.com/) and link the relevant argument for [the counterexamples](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/LINEAR-TRANSVERSALS.md) or [the threshold](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-611-clique-transversals/THRESHOLD.md).
