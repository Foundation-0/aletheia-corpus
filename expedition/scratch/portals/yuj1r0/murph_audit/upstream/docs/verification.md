# Lean verification guide

[Article](../paper/murph-conjecture.pdf) · [Conjecture statement](statement.md) · [Review guide](review.md)

The repository uses Lean 4.19.0 with its standard libraries and no external Lean packages. The point of the project is to give a reader two kinds of result, concrete finite proofs and general deductions whose hypotheses can be inspected separately.

## Build and inspect

From the repository root with the pinned toolchain available, run

~~~sh
lake build
lake env lean Audit.lean
~~~

[Audit.lean](../Audit.lean) traverses theorem declarations in the `Formality` namespace and fails on a dependency outside `propext`, `Classical.choice` and `Quot.sound`. It also prints the dependencies of selected proofs. Its count includes automatically generated lemmas. The [reference output](audit.txt) is provided for comparison. `make check` also scans the sources for placeholder declarations and runs the Python examples’ unit tests.

A declaration with explicit hypotheses can be free of axiom dependencies. That establishes an implication. A reader must still examine whether its hypotheses have been proved for the intended system.

## Where the open problem lives

- [Gap.lean](../Formality/Gap.lean) defines formulas, semantics, word lengths, verifiers, `Gap` and `Match`. `gap_iff_not_match` proves that the gap is precisely the failure of the specified polynomial bound.
- [Syntax.lean](../Formality/Syntax.lean) builds `gapCode q` as syntax in a small first-order fragment. `gap_exact` identifies its meaning with `Gap (M q)` for every interpretation of the verifiers and every starting assignment. In particular the witness is fixed before the choice of pair.
- [Conjecture.lean](../Formality/Conjecture.lean) defines `Formality.Length.MurphConjecture` and `Formality.Length.RobustMurphConjecture` as propositions parameterized by a presentation and a family of upgrades. `JointProof` demands an actual proof word checked against that syntax tree.

These definitions do not establish either conjecture. A claim about the ZFC formulation requires the concrete presentation from the paper. Disproving a statement about an arbitrary choice of Lean record fields would not suffice.

## Murph alone, the team and the watch

The [solo question](murph-vs-team.md) compares ordinary direct proofs on the same goal. The paper compares all pairs against joint certificates and adds a provability requirement.

- [Murph.lean](../Formality/Murph.lean) proves `soloGap_iff_shortest` assuming solo completeness. The equivalence with failure of polynomial equivalence uses team soundness and polynomial reuse of solo proofs by the team. `soloGap_of_gap` needs two polynomial bounds. Some pair can reuse Murph’s proofs and the team can convert joint certificates to direct proofs. With these hypotheses the paper’s length gap implies the solo gap.
- [Budget.lean](../Formality/Budget.lean) proves `soloGap_iff_no_bigO` using explicit constants and thresholds. `fitsBudget_iff_shortest` and `soloGap_iff_deadlines` assume solo completeness. The latter allows a later finite deadline at which Murph succeeds.

`make check` also runs two standalone examples. [Deadline.lean](../examples/Deadline.lean) proves the minimum citation counts and `solo_expansion`, the factor-of-three upper bound. [Watch.lean](../examples/Watch.lean) proves both parity arguments. Its `Arrival` namespace checks that the public record establishes a valid delivery, that the method is unrecoverable from that record, and that disclosing it later allows recovery. The [one-bit calculation](at-arrival.md) adds an explicit distribution on four runs. The Lean proof covers the possible runs and their observations. The namespace audit above covers the library.

## Results by module

| Article | Source | Checked result | Scope |
| --- | --- | --- | --- |
| Proposition 2.2 and Example 2.3 | [Expression](../Formality/Expression.lean) | `not_expressible`, `mutual_nonexpressibility`, `intersection` | General obstruction and exact four-world example. The general finite Boolean converse is in the paper. |
| Proposition 2.5 | [Transfer](../Formality/Transfer.lean) | `sound`, `replay`, `simulation_replays`, `transfer` | Finite trees over site-specific formula types with explicit bridges and local rules. |
| Section 2, transmitted proof | [Witness](../Formality/Witness.lean) | `conclusion_without_replay` | A common goal has an independent local proof, while the specific transmitted tree has no faithful replay. |
| Definition 2.7 and Proposition 2.9 | [Extensions](../Formality/Extensions.lean) | `reach_base`, `reach_closed`, `reach_least`, `indistinguishable_reach`, `not_expressible_in`, `expressible_of_interpretation`, `factors_of_expressible` | Least closure, persistence of agreement, sufficient conditions for failure and success of representation, and factorization through an available view. The starting family and extension rules are inputs. |
| Theorem 3.1 | [Triangle](../Formality/Triangle.lean) | `realizable_iff`, `pair_counterexample`, `private_indefinable` | Exact finite projection and failure of representation even by two pooled views. |
| Propositions 3.2–3.3 | [Protocol](../Formality/Protocol.lean) | `derivable_iff_local`, `refute`, `target_by_split` | All local consequences and all predicates of an interface. The final case rule is external to the unconditional message system. |
| Theorem 4.2 and Corollary 4.3 | [Lamps](../Formality/Lamps.lean) | `jointIffCon`, `noPairProvesCon`, `pairIntersection`, `pairConIffCon`, `Example.separation` | Abstract search and provability laws. The four-world instance checks that they can hold simultaneously. |
| Theorem 5.3 | [Conjecture](../Formality/Conjecture.lean) | `unpack_pack`, `pack_length`, `relay_complete`, `sound_iff_consistent` | Concrete encoding of the paired certificate. Soundness and completeness use explicit table and finite-claim hypotheses. |
| Theorems 7.1–7.2 | [Gap](../Formality/Gap.lean) and [Conjecture](../Formality/Conjecture.lean) | `gap_excludes_contradiction`, `no_optimal_of_gaps`, `no_bounded_witnesses`, `no_decider` | Explicit proof-size inequalities. The no-decider result is for the specified enumeration. |
| Theorems 8.2 and 8.4 | [Strength](../Formality/Strength.lean) | `strictComparison`, `noUniversalProof`, `everyInstance` | Abstract derivability, axiom extension, consistency transfer and totality representation. |
| Appendix A | [Records](../Formality/Records.lean) | `recovery_iff`, `certification_iff`, `no_finite_all_zero_certificate` | Extensional recovery and adaptive finite point-query obstruction. Probabilistic calculations are separate. |

## What the closure result establishes

`Reach` intersects every closed family containing the initial presentations. `ExpressibleIn` asks for one sentence in one reachable presentation that agrees with a predicate across all worlds. The persistence theorem requires the initial languages and each rule to preserve agreement on the chosen pair of worlds. It does not decide which rules encompass every extension of present mathematical practice. That question is separate from the proof-length conjecture.

## Remaining obligations

1. **Arithmetic.** Construct a concrete syntax, proof calculus, proof enumeration and diagonal fixed point. Instantiate `Lamps.Calculus`, `Realization` and the intended completeness interpretation. Derive the finite-witness laws inside the base. An example with four valuations does not perform this construction.
2. **Implicit proofs.** Implement the table compiler, syntax checks, verification clocks and accepting traces. Prove `TableLaws`, polynomial overhead, inclusion and explosion bounds for the chosen calculus. Relate `checkU` to an arithmetic translation of `gapCode`.
3. **Complexity.** Connect the enumeration to all deterministic polynomial-time checkers. Connect `BoundedWitnesses` and `Decider` to the standard definitions of NP, coNP and P. The repository contains no Lean proof of P versus NP.
4. **Metamathematics.** Instantiate `Strength.Scheme` with the actual arithmetic sentences and obtain Gödel’s second theorem, consistency transfer, the SAT-search equivalence and finite support for this base. The abstract implication to a sentence called θ takes the corresponding base implication as an input.

The original formal systems need not themselves use Lean. Lean serves as a metatheory for the definitions and the proofs listed here.

