# Lean formalization of the eight-atom Searles counterexample

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof of the flippable-pair and facet counts with Claude Sonnet 5.6 in [PR #2865](https://github.com/1337isnot1337/solved-conjectures/pull/2865). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/5198da63300918b76f25b8e1041313cbf798e770) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51494249675/job/159137512374).

The integer certificate and its first Lean check are by [@farilyaz](https://github.com/farilyaz) and are in [`SearlesCertificate`](../../lean/Conjectures/SearlesCertificate.lean). The module [`SearlesFacets`](../../lean/Conjectures/SearlesFacets.lean) imports it and connects it with the sets, orders and facets of the [proof](PROOF.md). No hypothesis is assumed.

## Definitions

All are in the namespace `Searles`.

* `weight` is the vector (35, 73, 96, 143, 192, 402, 420, 804) and `total x a` is the sum of the entries of `x` over the set `a` of atoms.
* `Representable w` says that the weights are positive and the subset sums are distinct.
* `FlippablePair w A B` says that `A` and `B` are disjoint and that for every `D` disjoint from their union, `B ∪ D` immediately follows `A ∪ D`.
* `region` is the set of positive points of the probability simplex which order all subsets as `weight` does. `chamber` is defined by the corresponding weak inequalities, and `closure_region` proves that `chamber` is the closure of `region`.
* `IsFacet f` says that `f` is an exposed face of the chamber and that the differences of its points span a space of dimension six.

## Results

| Declaration | Statement |
|---|---|
| `flippable_count` | The order has exactly 35 flippable pairs. |
| `flip_representable` | For each flippable pair there are representable weights whose order is the original order with every translate of the pair exchanged. |
| `closure_region` | The closure of the region of the order is the chamber. |
| `finrank_chamber` | The chamber has dimension seven. |
| `many_facets` | There are at least 35 distinct facets. |
| `setOf_isFacet` | The facets of the chamber are exactly the 35 walls. |
| `chamber_facet_count` | The chamber has exactly 35 facets. |
| `searles_prediction_false` | The weights are representable and both counts exceed the Fibonacci number 34. |

The facet argument differs from the appeal to Proposition 1 of the source in the written proof. Every difference between consecutive sets of the order is a sum of at most six of the 35 flip normals, so these 35 inequalities cut the chamber out of the simplex. Each has a point at which it is the only tight one. A face of dimension six must lie on one of these walls and then equals it.

## Coverage

The assertions of the result are covered: 35 flippable pairs, all 35 flips representable, and exactly 35 facets. These give the two lower bounds, at least 35 for the maximum number of flippable pairs and for the maximum number of facets on eight atoms, and so contradict both Fibonacci formulas. The two maxima are not defined in Lean; the passage from this one order to the lower bounds is immediate. The exact values of the two maxima, their equality and other numbers of atoms are not determined here or in the written proof.

## Checks

`lake build Conjectures.SearlesFacets` succeeds under the default lakefile (`-M4500`). The module reports only `propext`, `Classical.choice` and `Quot.sound` for the main theorems. It uses no `sorry`, custom axiom or `native_decide`. It is imported by `lean/Conjectures.lean` and registered in `lean/ProofAudit.lean` and `scripts/verify_lean.sh`. An agent reviewed the statements adversarially against the written proof; this is not independent human review.
