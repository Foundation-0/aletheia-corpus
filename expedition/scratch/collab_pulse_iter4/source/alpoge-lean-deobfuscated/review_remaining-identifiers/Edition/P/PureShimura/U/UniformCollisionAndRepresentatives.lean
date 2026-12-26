/- Reading edition
States a size-uniform pigeonhole collision for lattice data, finiteness of rational
representatives up to bounded adelic denominators, and that admissible torus elements lie
in an adjoint polynomial algebra.
-/

import P.PureShimura.T.TorusCentralizerAndCoreReduction
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2
open Transfer4 (logT Lower2)
open SourceHypotheses (shareChannel)

def UniformPigeonholeCollision : Prop := ∀ n₀ : ℕ, forAllLargePrimeData fun {D _ p _} e c => ∀ (M N : ℕ) γ θ (ι : Type) (s : Finset ι) (P : ι → CoordinateFamily e)
  (a : ι → SquareMatrix D.n (HasBoundedProjectiveCoords p)), logT p M → (M * N * p) ^ c < s.card → θ ∈ LinearGroup D p → (∀ i ∈ s, slashAction2 (P i) γ ∧ IntegralChangeOfBasis (P i) ((P i).rightMulA θ) ∧
    a i ∈ LinearGroup D p ∧ (∀ k, hasDenominatorBound n₀ ((a i)⁻¹ * γ ^ k * a i)) ∧ hasDenominatorBound N ((a i)⁻¹ * θ * a i)) → ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ ∃ κ ∈ levelCongruenceSet D p M,
      let η := a i * κ * (a j)⁻¹
      η ∈ e.hImageMem4 ∧ η * γ = γ * η ∧ η * θ = θ * η ∧ IntegralChangeOfBasis ((P i).rightMulA η) (P j)
def FiniteRationalRepresentatives : Prop := ∀ D : Datum2, ∃ (N₀ : ℕ) (𝒮 : Finset (SquareMatrix D.n ℚ)), (∀ P ∈ 𝒮, Lower2 N₀ P) ∧ ∀ (p N : ℕ) (a : SquareMatrix D.n (HasBoundedProjectiveCoords p)), p.Prime →
  Lie.isAutomorphismMatrix D.L a → hasDenominatorBound N a → ∃ P ∈ 𝒮, ∃ d α, normProduct.IsBoundedIsogeny D D d α ∧ hasDenominatorBound 1 (a⁻¹ * auxWidth p (α * P))
def AdjointGenerated : Prop := ∀ (D : Datum2) 𝔱 x s, isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 s → ∃ t ∈ 𝔱, s ∈ Algebra.adjoin ℚ {ad D.L ℚ t}

end PureShimura2.LatticeModel
