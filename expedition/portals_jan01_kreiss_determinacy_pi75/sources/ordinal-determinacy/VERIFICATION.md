# Scope of the Lean verification

[Section 25](paper/determinacy.pdf#page=95) explains the transitive-set interpretation, differences between the written and formal proofs and the limits of the checks. The [v3 statement guide](evidence/v3/CORRESPONDENCE.md) maps the results of §§22–24 and the new introductory claims to Lean declarations and their hypotheses.

## Version 3

The [joint theorem](lean/V3Becker/Review.lean#L49) takes `Standard.StructureVopenka Ω` as its only large-cardinal premise. It extends [V3Main.combined](lean/V3Main/Combined.lean) on the original witnesses. The [type check](evidence/v3/CheckReview.lean) compares the premise, existential quantifiers and original conclusions before unfolding. The [expanded statement](evidence/v3/ReviewTypes.lean) spells out the new applications. The general theorems with independent hypotheses have their own quantifiers and exports.

| Selected proof | Named roots | Reachable declarations | Export records |
| --- | ---: | ---: | ---: |
| [V3Main.paper](evidence/v3/v3a/paper/acceptance.json) | 1 | 33,723 | 34,516 |
| [V3Main.combined](evidence/v3/v3b/paper/acceptance.json) | 1 | 33,749 | 34,542 |
| [V3Becker.with_opening](evidence/v3/paper/acceptance.json) | 1 | 33,771 | 34,564 |
| [Final aggregate](evidence/v3/aggregate/acceptance.json) | 13 | 33,771 | 34,564 |
| [Corollary 24.3](evidence/corollary243/acceptance.json) | 1 | 18,664 | 19,174 |

The counts overlap. All 13 final roots already occur in the single joint export. The two streams have the same SHA-256 digest. The [three-stage records](evidence/v3/) cover 14 selections, each with its own negative control. The explicit dependency traversals agree. The stored summaries omit some dependencies at 121 declarations in the final joint selection, with none at the root. See the [differences](evidence/v3/paper/live/differences.tsv) and [root](evidence/v3/paper/live/roots.tsv).

### Corollary 24.3

The [separate proof](checks/v3/Corollary243.lean) uses [the ground relation](lean/Continuum/GroundCodes.lean#L10) for the forcing extension of the original model. It derives elementarity and Ramseyness for every allowed parameter and strict inclusion in generic HOD for the empty parameter. It has its own [three-kernel export and controls](evidence/corollary243/).

The paper makes no assertion that the intersection has no measurable cardinals. The [auxiliary formalization](lean/V3Main/Further.lean#L44) includes a proved equivalence and a separate implication with an explicit extra hypothesis. The [joint proof](evidence/v3/coverage.json) and the dedicated corollary do not invoke that implication or assume the extra hypothesis. The historical namespace `V3Becker` identifies the verification work on this question.

### Limits

Lean verifies statements expressed in the formal definitions. The formalization assumes the indicated large cardinal for the joint construction. It does not prove existence of that cardinal or the syntactic consistency inference. The illustrative examples, general variable-move variant, Corollaries 17.5 and 18.3, Proposition 18.4 and the written deductions specified in §25 lie outside the formal claims. Mathematical review is needed to assess the correspondence between prose and Lean and the attribution of results.

## Original joint theorem and relative comparison

The mathematical attribution of the relative ordinal comparison theorem is to Gabriel Goldberg.

| Declaration | Scope |
| --- | --- |
| [VerificationMaster.result](lean/VerificationMaster/Result.lean) | One premise, `Standard.StructureVopenka Ω`. One tuple of witnesses and one restoration for all five clauses of the main theorem, including the identification of the actual canonical model. |
| [GoldIntegration.negative](lean/GoldIntegration/Comparison.lean) | In the indicated transitive ZF model with AD, two measures on a single surjective image of Cantor space have no internal comparison. |
| [VerificationMaster.Goldberg.ordinal_ua](lean/Goldberg/AllOrdinals.lean) | For a transitive ZFC model and its relative inner model $L(\mathbb R)$ satisfying integer determinacy, comparison holds for all ordinal domains of the inner model. The two domains may differ. |
| [VerificationMaster.Goldberg.commonreal](lean/Goldberg/CommonReal.lean) | The relative model has both ordinal comparison and the obstruction on a real image. |
| [GoldIntegration.paper](lean/GoldIntegration/Paper.lean) | The joint theorem and Corollary 5.4. The relative models in the second conjunct have their own quantifiers. |

See the [printed Lean types](verification/types.txt), [declaration index](verification/endpoints.tsv), [direct type checks](checks/integration/CheckDirect.lean) and [proof dependency tests](checks/integration/ProofRoutes.lean). The proofs do not establish the existence of a Vopěnka cardinal or formalize the syntactic consistency inference. The correspondence of the formal definitions to the paper is a matter for mathematical review.

### Earlier records

The core replay rebuilt 2,005 production modules and 22 audit modules. The extension added 335 Goldberg proof modules, three specialist checks, two integration modules and four checks. The two stages have separate replay kits. The compiler used Lean 4.36.0 with implicit variables disabled and warnings promoted to errors.

| Selected export | Named roots | Declarations reached through types and bodies | Export records |
| --- | ---: | ---: | ---: |
| [Joint theorem](evidence/clean-logs/original/acceptance.json) | 1 | 25,779 | 26,441 |
| [Ordinal comparison](evidence/clean-logs/positive/acceptance.json) | 1 | 14,974 | 15,343 |
| [Combined theorem](evidence/clean-logs/paper/acceptance.json) | 1 | 29,655 | 30,377 |
| [Combined audit selection](evidence/clean-logs/aggregate/acceptance.json) | 1,515 | 29,839 | 30,561 |

The counts overlap. The [nine export cases](verification/cases.tsv) include proofs and deliberate corruptions. Lean, offline Doppio and Nanoda each accepted the proof and rejected the corruption in every case. Doppio ran each verdict three times. The [declaration comparison](evidence/clean-logs/paper/report.txt) checked normalized statements and bodies against the live environment. Separate tests rejected [well-typed changes to the intended theorem](evidence/clean-logs/paper/substitutions.json) and duplicate selections.

The uncached dependency walks permit only `propext`, `Classical.choice` and `Quot.sound`. Stored axiom summaries omitted dependencies on 118 declarations in the combined selection, affecting four requested roots. The explicit walks and export checks agreed. See the [recorded differences](evidence/clean-logs/aggregate/live/differences.tsv) and [per-root results](evidence/clean-logs/aggregate/live/roots.tsv). Choice in Lean's metatheory does not supply a choice principle to the inner model.

## Reproducing the checks

The [build guide](BUILDING.md) separates the fast file check, the manuscript build and the full proof replay. The original verifier inputs are preserved byte for byte, including historical build documentation. The additional v3 sources are identified in the [source ledger](verification/v3-sources.sha256). The current manuscript and verification scope are given here and in [the public PDF](paper/determinacy.pdf).
