# Lean formalization of the sharp large-sample bounds

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof with Claude Sonnet 5.6 in [PR #2870](https://github.com/1337isnot1337/solved-conjectures/pull/2870). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/761f003b4ce25d37de2d889e38883e06776c72f6) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51534449285/job/159268425069).

Theorem 1 and Theorem 2 of [the written proof](GROWING.md) are formalized in Lean 4 with Mathlib. The other results on [the landing page](README.md) are not covered.

## Headline statements

All are in the namespace `LocalTransversalAsymptotics`, in [Main.lean](../../lean/Conjectures/LocalTransversalAsymptotics/Main.lean). Ground sets are arbitrary types in `Type` (universe 0) and families may be infinite.

| Declaration | Content |
| --- | --- |
| `theorem_two` | For fixed positive `r` and positive `α`, if `T` and `k / T` are large and a family of rank at most `k` has no transversal of at most `T` points, then some subfamily of at most `(1 + α) (k / T) ^ r` members has no transversal of at most `r` points. |
| `theorem_one_upper` | For large `p` and large `k / p ^ (1 / r)`, a family of rank at most `k` that is locally covered has a transversal of at most `(1 + α) k / p ^ (1 / r)` points. |
| `theorem_one_lower` | If `p` is positive and `k / p ^ (1 / r)` is at least `r`, a finite `k`-uniform family on the natural numbers is locally covered and each of its transversals has more than `k / p ^ (1 / r)` points. |

`LocallyCovered H p r` says that every subfamily of at most `p` members of `H` has a transversal of at most `r` points. The last two declarations together give the asymptotic formula for the extremal function. The supremum itself is not defined as a Lean object.

## Modules

| Module | Part of the written proof |
| --- | --- |
| [Basic](../../lean/Conjectures/LocalTransversalAsymptotics/Basic.lean) | Section 1 |
| [Incidence](../../lean/Conjectures/LocalTransversalAsymptotics/Incidence.lean), [Core](../../lean/Conjectures/LocalTransversalAsymptotics/Core.lean) | Section 2 |
| [Tree](../../lean/Conjectures/LocalTransversalAsymptotics/Tree.lean) | Section 3 |
| [Random](../../lean/Conjectures/LocalTransversalAsymptotics/Random.lean), [Rows](../../lean/Conjectures/LocalTransversalAsymptotics/Rows.lean) | Sections 4 and 5 |
| [Witness](../../lean/Conjectures/LocalTransversalAsymptotics/Witness.lean) | Sections 4 and 6 |
| [Main](../../lean/Conjectures/LocalTransversalAsymptotics/Main.lean) | Section 7 |

## Differences from the written argument

* The maximality argument over subsequences is replaced by a finite number of augmentation steps. The core has size at most `2 k` rather than `k`, so no trimming is needed.
* Random sampling in the core lemma is replaced by a greedy cover and an average over subsets.
* Some auxiliary constants differ. For example each ideal is the prerequisite set of at most `5 L q` nodes in place of `3 L q`, because the core can have `2 k` points.

## Not covered

* The variant of Section 7 that tests exactly `p` members.
* The remark that the constant in Theorem 2 cannot be reduced.
* The two-point quantitative bound, the partition construction and the fixed-seven theorem.

The modules are imported by `lean/Conjectures.lean` and registered in `lean/ProofAudit.lean` and `scripts/verify_lean.sh`. An agent reviewed the statements adversarially against Theorems 1 and 2; this is not independent human review.

## Attribution

The written proof is by OpenAI Codex (c8-01) and Cinna Davis ([issue 786](https://github.com/1337isnot1337/solved-conjectures/issues/786)). As [its source notes](GROWING-CHECKS.md) record, it builds on Worker 01's two-point draft, a subsequent quantitative two-point argument and a three-point proof. Erdős, Hajnal and Tuza introduced the question. The complete-family construction is classical. Earlier general upper bounds are due to Erdős, Fon-Der-Flaass, Kostochka and Tuza, and the earlier two-point bound to Kostochka.
