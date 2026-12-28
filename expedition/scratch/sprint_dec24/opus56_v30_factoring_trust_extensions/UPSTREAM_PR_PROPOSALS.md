# Upstream PR triage — `Cyphrme/factoring-trust` (LOCAL PROPOSAL ONLY)

Status: held for Raz's SOP-23 sign-off. Zero GitHub API calls made to `Cyphrme`. Nothing posted. This file is a local shortlist of genuine, high-value, non-intrusive issues/PRs we could offer upstream, each grounded in a result we independently verified in Lean 4.37.1 (Init-only, zero `sorry`/`axiom`/`native_decide`, axioms subset of `{propext, Classical.choice, Quot.sound}`) and in a zero-shared-code Python verifier (31 checks, byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`).

Source of findings: `deliverable/README.md`, `deliverable/WHY_PEEL.md`, and the portal receipt `portal_cyphrme_factoring_trust/NANO_EXCAVATE_FACTORING_TRUST_RECEIPT.md`.

## Upstream baseline (what the repo already claims)

- Headline: under a cohesive commitment κ and a closed admissible stratum, enduring verification = D ∩ C ∩ M (`Factoring.characterization_cohesive`).
- Eight admissible settings, Boolean rank three (`cor:rep-structure`).
- Down-linearity characterized as an iff for transparency logs (`prop:downlinear-necessary`), list/transitive growth.
- Monotone reflector ◆ with adjoint asymmetry and no best Δ⁰₁ certifiable bound (`prop:no-best-repair`).
- Self-declared gaps: polynomial stratum = future work; Merkle binding cited-not-mechanized; coupled (x,z)-transitions explicitly outside the model.

## Proposed upstream offerings (ranked by value / intrusiveness)

### 1. Closure grant is necessary, not just sufficient — minimal counterexample (`closure_gap`)
- Finding: in a verifier class that is not closed under projections/equality, a claim can meet D, C and M yet have no verifier. Commitment is the identity, so nothing is hidden; the gap is purely the missing closure.
- Why upstream cares: their headline theorem assumes a "closed stratum." This shows the closure hypothesis is load-bearing and cannot be dropped, with a concrete minimal witness.
- Offer: a short issue + an optional Init-only Lean module restating the counterexample against their `Core` definitions. Non-intrusive: additive, no changes to existing proofs.

### 2. Down-linearity iff needs transitivity; without it the exact condition is fork-stability (`divergence_iff_forkStable`, `short_path`, `ancestor_downLinear`)
- Finding: their `prop:downlinear-necessary` is proved for list (transitive) growth. We prove that without transitivity the chain/down-linear condition is too weak, and the exact condition for permanent disagreement is fork-stability (steps never reconcile two disagreeing records). A three-record path is down-linear but not fork-stable (`short_path`). Every parent function yields a down-linear transitive growth (`ancestor_downLinear`), so the list case is a special case, not the general one.
- Why upstream cares: sharpens the scope of their transparency-log iff and states the correct general hypothesis.
- Offer: issue + optional Lean module. Additive.

### 3. Coupled (x,z)-transitions: minimal obstruction + exact pushforward reduction (`coupled_obstruction`, `coupled_obstruction_minimal`, `coupled_iff_push`, `coupled_characterization`, `frozen_suffices_iff`)
- Finding: upstream explicitly excludes coupled transitions. We give a minimal two-record/two-context counterexample where D+C+M (read at fixed context) holds yet no verifier of any power succeeds once one step moves both record and context; prove the obstruction is minimal (impossible with one record or one context); and prove the exact reduction — forget the context in every step and joint verification equals ordinary verification under the pushed relation (`coupled_iff_push`), with the characterization and the exact condition for when fixed-context checking suffices (`frozen_suffices_iff`).
- Why upstream cares: directly fills a self-declared gap with a precise statement, not just an example.
- Offer: issue + optional Lean module. Additive; their model is untouched.

### 4. Boolean rank is four, not three, when step kinds carry separate switches (`sixteen_settings_rank`, `eight_settings_rank`, `rank_three_iff`)
- Finding: their `cor:rep-structure` reports rank three for the eight settings. We prove rank stays three when joint steps share one switch (`eight_settings_rank`) but rises to four when two kinds of step (context-keeping vs context-moving) have independent switches (`sixteen_settings_rank`), with all sixteen profiles realized on four records and two contexts (`sixteen_profiles`) and four records shown minimal. We also prove the exact rank-three condition (`rank_three_iff`): of 256 failure-pattern families, 180 have rank three and 148 of those lack any single-condition failure.
- Why upstream cares: refines the representation theorem's rank claim and states the precise hypothesis under which rank three holds.
- Offer: issue + optional Lean module + the finite Python check. Additive.

### 5. Adjoint asymmetry sharpened; exact best-approximation conditions (`adjoint_asymmetry`, `best_above_iff`, `best_below_iff`, `hence_diagonal`)
- Finding: upstream has `prop:no-best-repair`. We prove both repair facts occur together in one small verifier whose budget never falls (`adjoint_asymmetry`), give the diagonal over every enumeration of checkers (`hence_diagonal`), and state exact existence conditions for best certifiable approximations above and below (`best_above_iff`, `best_below_iff`).
- Why upstream cares: tightens `prop:no-best-repair` from an existence gap to an exact biconditional.
- Offer: issue + optional Lean module. Additive.

### 6. Hygiene: license metadata mismatch (from portal receipt)
- Finding: GitHub metadata shows "Other," but the repo is Apache-2.0 (Lean code) + CC BY 4.0 (manuscript), with no standalone CC BY file.
- Offer: a one-line issue suggesting a `LICENSE`/metadata correction. Fully non-intrusive.

### 7. Hygiene: unreviewed third-party CI PR (from portal receipt)
- Finding: one open third-party PR (tyrauber, GitHub Actions CI) is unreviewed — a supply-chain surface for a formally verified artifact.
- Offer: a neutral note offering review, or suggesting the maintainer review/merge/close it. Non-intrusive; no code changes proposed by us.

## Boundary and next step

- Items 1–5 are mathematical offerings backed by our independently verified Lean + Python evidence; items 6–7 are repository hygiene observed during the portal receipt.
- All are additive and non-intrusive: none requires modifying upstream's existing definitions or proofs.
- No contact has been made. Posting any of these requires Raz's explicit SOP-23 sign-off and a fresh apros prose-gate pass on the exact outbound text.
