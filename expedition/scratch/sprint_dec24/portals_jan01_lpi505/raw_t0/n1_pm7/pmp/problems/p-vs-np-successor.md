# Which Computational Universe Do We Live In?

## Statement

John Baez's 7th Post-Millennium Problem asks which of Impagliazzo's five computational worlds (Algorithmica, Heuristica, Pessiland, Minicrypt, Cryptomania) we inhabit.

As a separate `NP ⊈ P/poly` placeholder, [`PvsNPSuccessor.lean`](../PostMillenniumProblems/Complexity/PvsNPSuccessor.lean) formalizes circuit complexity (`NPNotInPPoly`, `PNeNP`, Shannon's counting lower bound `exists_hard_boolean_function`, `shannon_circuit_lower_bound`, `shannon_depth_lower_bound`, and `np_not_in_ppoly_implies_p_ne_np`). Nothing in it formalizes a classification among the five worlds.

## Why It Matters

Successor to the P vs NP problem.

## Current State

**Statement formalised** (`sorry`-free):
- [`PvsNPSuccessor.lean`](../PostMillenniumProblems/Complexity/PvsNPSuccessor.lean): `ImpagliazzoModel`, `Algorithmica`–`Cryptomania`, `impagliazzo_five_worlds_exhaustive`, `impagliazzo_five_worlds_pairwise_disjoint`, `NPNotInPPoly`, `PNeNP`, `exists_hard_boolean_function`, `shannon_circuit_lower_bound`, `shannon_depth_lower_bound`, and `np_not_in_ppoly_implies_p_ne_np`.
- [`PolyTime.lean`](../PostMillenniumProblems/Complexity/PolyTime.lean): `InP` and `InNP` over Mathlib's `Turing.TM2ComputableInPolyTime`.
- [`Circuits.lean`](../PostMillenniumProblems/Complexity/Circuits.lean): `Circuits.Circuit`, `PolyCircuitFamily`, and `InPPoly` (non-uniform polynomial-size Boolean circuit families).
- [`Simulation.lean`](../PostMillenniumProblems/Complexity/Simulation.lean): `inP_subset_inPPoly` (`P ⊆ P/poly` proved unconditionally over `FinTM2`), `tm2ComplexityModel`, `tm2_np_not_in_ppoly_implies_p_ne_np`, `InFP`, `TM2HasAvgCaseNP`, `TM2HasOWF`, `tm2_not_avgCaseNP_implies_pNeNP` (proved unconditionally), `tm2ImpagliazzoModel`, `tm2_impagliazzo_five_worlds_exhaustive`, and `tm2_impagliazzo_five_worlds_pairwise_disjoint`. On `tm2ImpagliazzoModel`, `p_subset_ppoly` and `not_avgCaseNP_implies_pNeNP` are proved over `FinTM2`, while `pke_implies_owf` and `owf_implies_not_avgCaseNP` remain explicit reduction hypotheses. (The remaining lemmas in `Simulation.lean` are circuit-simulation infrastructure turning a `FinTM2` machine into a polynomial-size circuit family; the complexity claims live in `PvsNPSuccessor.lean`.)

## What Would Have to Be True to Finish

Formalisation of the remaining cryptographic reductions (`pke_implies_owf` and `owf_implies_not_avgCaseNP`), followed by a refereed, human-readable proof accepted by experts (per Baez's rules) and any Lean 4 formalization.

## Lean Files

- [`PostMillenniumProblems/Complexity/PvsNPSuccessor.lean`](../PostMillenniumProblems/Complexity/PvsNPSuccessor.lean)
- [`PostMillenniumProblems/Complexity/PolyTime.lean`](../PostMillenniumProblems/Complexity/PolyTime.lean)
- [`PostMillenniumProblems/Complexity/Circuits.lean`](../PostMillenniumProblems/Complexity/Circuits.lean)
- [`PostMillenniumProblems/Complexity/Simulation.lean`](../PostMillenniumProblems/Complexity/Simulation.lean)
