# SOP-22 · math0 #291 · Modularity and Hasse–Weil

**A — OBSTRUCTED.** Lean proves the negation of the supplied `modularityConjecture` on the PR pin.
`scout_fc/ModularityConjecture.lean:45–49,76–86` uses `qExpansion N`. For `N > 1` its first coefficient is 0 by period one. At `N = 1` every weight-two cusp form is zero.
[ModularityObstruction.lean](ModularityObstruction.lean) lines 66–113 prove this contradiction. A positive bridge is impossible.
Lines 117–168 verify the smooth count including infinity, and show raw `ap` changes under ℚ-rescaling at 2 and 3.
`HasseWeilFEDraft.lean:254–286` verifies all four coefficient laws at width one.

**B — DIRECT_BRIDGE.** The analytic completion satisfies global reflection. `HasseWeilFEDraft.lean:32–35,78–86` defines `Lambda` by the punctured limit and identifies it with `completed f`.
`HasseWeilFEDraft.lean:148–189,200–230` certifies `N > 1`, the same cusp form and sign, exact bad-prime support, summability, entire L and Λ, `1/3 ≤ ‖L 4‖` and `Λ(4) ≠ 0`.
The exact arithmetic conductor remains unproved (`XL/Classic/Stages.lean:31–38`). The raw totalized Gamma product fails at −2 (`HasseWeilFEDraft.lean:233–249`).

```lean
theorem ModularityConjecture.refute (E : WeierstrassCurve ℚ) [E.IsElliptic] :
  ¬ ModularityConjecture.modularityConjecture E
open Math0.HasseWeilFE
theorem Math0.HasseWeilFE.functionalEquation (E : WeierstrassCurve ℚ) [E.IsElliptic] :
  ∃ N : ℕ, 0 < N ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∃ L : ℂ → ℂ,
    (∀ z, AnalyticAt ℂ L z) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
    (∀ s, Lambda N L (2 - s) = w * Lambda N L s)
```
`#print axioms` for `refute`, `certified` and `functionalEquation` each gave `[propext, Classical.choice, Quot.sound]`.
The closed input is `OAI.NumberTheory.RankCircuits.LT.modularity` (`LT/Coda.lean:9–11`). Reflection uses `XL/Classic/Cadence.lean:64–91`.
Lean 4.34.1 and `leanchecker` passed on both files. B imports 1,378 of the 1,405 OAI modules and zero outside. No modularity premise.
3× R4 is inapplicable. No Python audit ran. The protected checkout was read-only.
[Full source map and checks](PR291_MODULARITY_FE_REPORT.md) · [FE proof](HasseWeilFEDraft.lean)
