/- Reading edition
States a chart reduction for small torus points, a limit property for Frobenius-twisted
tags, and a pigeonhole collision principle producing commuting congruence elements between
many compatible lattice data.
-/

import P.PureShimura.T.TorusCentralizerAndCoreReduction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2

def SmallPointChartReduction : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ Λ (Q : CoordinateFamily e) (Δ : IsUniformizerLike Λ Q) Z (ρ : ℝ), ActiveKeysBounded e.H e.μ Λ Z → (∀ i, e.v.ν (Z i) ≤ ρ) →
  (p : ℝ)⁻¹ ≤ ρ → ρ ^ (p - 1) < (p : ℝ)⁻¹ → ∃ U ev g, U.a ∈ levelCongruenceSet D p 3 ∧ FormAlgebra Q U ∧ Δ.On2 ρ U ev g ∧
    isWeightTriangular e.H e.μ (g⁻¹ * (e.C Δ.h * ex e.H Z))
def PrimeSubsetSelection : Prop := forAllLargePrimeData fun {D C p _} e _ => ∀ (f : ℕ) y y' u, C.GaloisCompatibleData (e.v.σ ^ f) y y' u → ∃ u' ∈ levelCongruenceSet D p 3, HasTaggedMatrixLimit u u'
def PigeonholeLatticeCollision : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ n₀ M N : ℕ, ∃ B, ∀ γ θ (ι : Type) (s : Finset ι) (P : ι → CoordinateFamily e)
  (a : ι → SquareMatrix D.n (HasBoundedProjectiveCoords p)), Transfer4.logT p M → B < s.card → θ ∈ LinearGroup D p → (∀ i ∈ s, slashAction2 (P i) γ ∧ IntegralChangeOfBasis (P i) ((P i).rightMulA θ) ∧ a i ∈ LinearGroup D p ∧
    (∀ k, hasDenominatorBound n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ hasDenominatorBound N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ levelCongruenceSet D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.hImageMem4 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ IntegralChangeOfBasis ((P i).rightMulA η) (P j)

end PureShimura2.LatticeModel
