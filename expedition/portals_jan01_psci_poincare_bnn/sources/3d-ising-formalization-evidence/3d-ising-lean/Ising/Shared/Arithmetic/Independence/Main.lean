import Ising.Shared.Theta.Growth.GrowthTheorem
import Ising.Shared.Arithmetic.Independence.Conditional

/-!
# Theorem 1.3 of the article: algebraic independence of the thermodynamic jets

* `artIndep_energy_jets_rat` (stage Z2, Proposition 7.3): `z, H, H'` are algebraically
  independent over `ℚ`. Otherwise Lemma 7.2 (`artIndep_weight_upper`, with `g = G = E(z²)`, whose
  logarithmic derivative is `H`, and `r = 1`) bounds `dim 𝒲_{Ḡ}(N)` by `O(N²)`, contradicting
  the superquadratic growth of Theorem 6.4 (`artIndep_superquadratic`, proved in
  `ArtTower*.lean`).
* `artIndep_energy_jets`, `artIndep_energy_u`: rank two for `H` and for the energy `u`
  (constant-field descent; `ℂ(z)(u, u') = ℂ(z)(H, H')`).
* `artIndep_free_energy_jets`, `artIndep_pressure_jets`: rank three for `F` and `P`. Here
  `F' = H`, `F'' = H'`, and `F` resp. `f_P = 2(P - log 2) = 2F - 3 log(1 - z²)` have integral
  exponentials `G` resp. `G²/(1 - z²)³`, so logarithmic separation (`artIndep_log_separation`)
  applies; `ℂ(z)(P', P'') = ℂ(z)(H, H')`.
* `artIndep_main`: the four statements together.

The proofs are routed through the conditional forms of `ArtIndepCond.lean`
(`artIndep_energy_jets_rat_of_growth`, `artIndep_main_of_growth`, …), which take the growth
statement of Theorem 6.4 (`artIndep_growthStatement`) as a hypothesis; the theorems here apply
them to `artIndep_growthStatement_holds`, i.e. to `artTower_growthStatement_holds`.
-/

noncomputable section

open PowerSeries

namespace Ising3D


/-! ## The exponential of `F` and the logarithmic derivative of `G` -/

/-- The growth statement holds: Theorem 6.4, proved in `ArtTower*.lean`
(`artTower_growthStatement_holds`). -/
theorem artIndep_growthStatement_holds : artIndep_growthStatement :=
  artTower_growthStatement_holds

/-- **Superquadratic growth (Theorem 6.4).** For the reduction `Ḡ` of `G(z) = E(z²)`,
`dim_{F₂} 𝒲_{Ḡ}(N) / N²` is unbounded. -/
theorem artIndep_superquadratic (E : ℤ⟦X⟧) (hE1 : constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = map (Int.castRingHom ℚ) E) :
    ∀ C : ℕ, ∃ N : ℕ, C * (N + 1) ^ 2 < Module.finrank (ZMod 2)
      (artIndepWeightSpan (map (Int.castRingHom (ZMod 2)) (expand 2 two_ne_zero E)) N) :=
  artTower_growthStatement_holds E hE1 hE

/-- **Stage Z2 (Proposition 7.3).** `z, H, H'` are algebraically independent over `ℚ`. -/
theorem artIndep_energy_jets_rat :
    AlgebraicIndependent ℚ ![(X : ℚ⟦X⟧), artIndepHQ, PowerSeries.derivative artIndepHQ] :=
  artIndep_energy_jets_rat_of_growth artIndep_growthStatement_holds

/-- **Rank two, energy jets (Theorem 1.3).** `z, H, H'` are algebraically independent over `ℂ`,
i.e. `trdeg_{ℂ(z)} ℂ(z)(H, H') = 2`. -/
theorem artIndep_energy_jets :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH] :=
  artIndep_energy_jets_of_rat artIndep_energy_jets_rat

/-- **Rank two, energy (Theorem 1.3).** For `J ≠ 0`, `z, u, u'` are algebraically independent
over `ℂ`, i.e. `trdeg_{ℂ(z)} ℂ(z)(u, u') = 2`. -/
theorem artIndep_energy_u (J : ℂ) (hJ : J ≠ 0) :
    AlgebraicIndependent ℂ
      ![(X : ℂ⟦X⟧), artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)] :=
  artIndep_energy_u_of artIndep_energy_jets J hJ

/-! ## Rank three -/

/-- **Rank three, free energy (Theorem 1.3).** `z, F, F', F''` are algebraically independent
over `ℂ`, i.e. `trdeg_{ℂ(z)} ℂ(z)(F, F', F'') = 3`. -/
theorem artIndep_free_energy_jets :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepF, PowerSeries.derivative artIndepF,
      PowerSeries.derivative (PowerSeries.derivative artIndepF)] :=
  artIndep_free_energy_jets_of artIndep_energy_jets

/-- **Rank three, pressure (Theorem 1.3).** `z, P, P', P''` are algebraically independent over
`ℂ`, i.e. `trdeg_{ℂ(z)} ℂ(z)(P, P', P'') = 3`. -/
theorem artIndep_pressure_jets :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepP, PowerSeries.derivative artIndepP,
      PowerSeries.derivative (PowerSeries.derivative artIndepP)] :=
  artIndep_pressure_jets_of artIndep_energy_jets

/-- **Algebraic independence of the thermodynamic jets** (Theorem 1.3), all four statements.
-/
theorem artIndep_main :
    AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepH, PowerSeries.derivative artIndepH] ∧
      (∀ J : ℂ, J ≠ 0 → AlgebraicIndependent ℂ
        ![(X : ℂ⟦X⟧), artIndepEnergy J, PowerSeries.derivative (artIndepEnergy J)]) ∧
      AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepF, PowerSeries.derivative artIndepF,
        PowerSeries.derivative (PowerSeries.derivative artIndepF)] ∧
      AlgebraicIndependent ℂ ![(X : ℂ⟦X⟧), artIndepP, PowerSeries.derivative artIndepP,
        PowerSeries.derivative (PowerSeries.derivative artIndepP)] :=
  artIndep_main_of_growth artIndep_growthStatement_holds

end Ising3D
