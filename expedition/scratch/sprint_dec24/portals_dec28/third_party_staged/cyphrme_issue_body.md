We built an Init-only Lean 4 extension of the Factoring Trust framework and an independent Python verifier. The full study is public at https://github.com/Foundation-0/math0/pull/429 (94 theorems, 8 modules, zero dependencies beyond the Lean core; the Python script shares no code with Lean and checks 31 finite cases).

Five results may be useful upstream. All are additive; nothing below requires changing existing definitions or proofs.

## 1. Closure of the verifier class is load-bearing

The characterization theorem assumes a closed admissible stratum. We constructed a minimal counterexample showing this hypothesis cannot be dropped: a verifier class not closed under projections and equality admits a claim that is determined, certifiable, and monotone yet has no verifier.

The commitment function is the identity, so nothing is hidden (`closure_gap`).

## 2. Down-linearity without transitivity

The transparency-log iff is proved for list (transitive) growth. Without transitivity, the chain condition is too weak: three records on a path can be down-linear without fork-stability, and permanent disagreement occurs exactly when steps never reconcile two disagreeing records (`divergence_iff_forkStable`, `short_path`).

Every parent function yields a down-linear transitive growth, so the list case is a special case (`ancestor_downLinear`).

## 3. Coupled record-and-context steps

The model explicitly excludes steps that move both record and context. We give a minimal two-record, two-context counterexample where D, C, and M hold at fixed context yet no verifier succeeds once one step moves both (`coupled_obstruction`, `coupled_obstruction_minimal`).

We also prove the exact reduction: forget the context in every step, and joint verification equals ordinary verification under the pushed relation (`coupled_iff_push`), with the precise condition for when fixed-context checking suffices (`frozen_suffices_iff`).

## 4. Boolean rank is four with independent step switches

The representation theorem reports rank three for eight settings. We prove rank stays three when joint steps share one switch (`eight_settings_rank`) but rises to four when context-keeping and context-moving steps have independent switches (`sixteen_settings_rank`).

All sixteen profiles are realized on four records and two contexts, and four records is minimal. The exact rank-three condition is also proved: of 256 failure-pattern families, 180 have rank three (`rank_three_iff`).

## 5. Adjoint asymmetry sharpened to exact conditions

The no-best-repair result is tightened from an existence gap to a biconditional. Both repair facts occur together in one small verifier whose budget never falls (`adjoint_asymmetry`), a diagonal argument covers every enumeration of checkers (`hence_diagonal`).

Exact existence conditions are stated for best certifiable approximations above and below (`best_above_iff`, `best_below_iff`).

## License detection

The repository now carries an Apache-2.0 LICENSE file, but GitHub still reports the license as "Other" (API returns `NOASSERTION`). This is likely because the LICENSE file uses a non-standard copyright holder line that the SPDX matcher does not recognize.

Adding a standard Apache-2.0 boilerplate notice may help GitHub detect it correctly.

Happy to open separate issues for any of these if that is easier to triage, or to prepare Lean modules that restate specific results against the existing `Core` definitions.