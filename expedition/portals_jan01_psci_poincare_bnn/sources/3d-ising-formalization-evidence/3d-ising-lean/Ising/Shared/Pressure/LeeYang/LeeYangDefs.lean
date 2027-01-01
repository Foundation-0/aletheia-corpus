import Ising.Shared.Foundations.GibbsModel

/-!
# Lattice-gas polynomial, Mayer coefficients and the pressure series in a field: definitions

Verbatim from `Challenge_full.lean` (section "Lee–Yang expansion, low-temperature objects and
the Curie–Weiss model"), plus the auxiliary finite-volume coefficient `gasLogCoeff`.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The lattice-gas polynomial `Ξ_Λ(z) = Σ_{S ⊆ Λ} z^{|S|} e^{-2K |∂S|}`, where `∂S` is the set
of bonds of `Λ` with exactly one end in `S`; `Z_Λ(K, h) = e^{K |bonds| + h |Λ|} Ξ_Λ(e^{-2h})`. -/
def latticeGasPoly (Λ : Finset Site) (K : ℝ) : ℝ[X] :=
  ∑ S ∈ Λ.powerset, Polynomial.monomial S.card
    (Real.exp (-2 * K *
      (((bonds Λ).filter fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)).card : ℝ)))

/-- The Mayer coefficient `b_n(K)`: the coefficientwise limit over boxes of the coefficient of
`zⁿ` in `N⁻¹ log Ξ_B(z)`, so that the pressure in a field is
`3K + h + Σ_n b_n(K) e^{-2hn}`. -/
def mayerCoeff (n : ℕ) (K : ℝ) : ℝ :=
  limUnder atTop fun L : Fin 3 → ℕ ↦
    PowerSeries.coeff n ((PowerSeries.log ℝ).subst
      (((latticeGasPoly (box L) K : ℝ[X]) : ℝ⟦X⟧) - 1)) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)

/-- `P(K, h) = 3K + h + Σ_{n ≥ 1} b_n(K) e^{-2hn}`. -/
def fieldPressureSeries (K h : ℝ) : ℝ :=
  3 * K + h + ∑' n : ℕ, mayerCoeff (n + 1) K * Real.exp (-2 * h * ((n : ℝ) + 1))

/-- The coefficient of `zⁿ` in `log Ξ_Λ(z)` (finite volume, not normalised). -/
def gasLogCoeff (Λ : Finset Site) (K : ℝ) (n : ℕ) : ℝ :=
  PowerSeries.coeff n ((PowerSeries.log ℝ).subst
    (((latticeGasPoly Λ K : ℝ[X]) : ℝ⟦X⟧) - 1))

end

end Ising3D
