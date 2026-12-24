/- Reading edition
Defines minimality stable under adjoining constants and a proposition that a specialised
point either has a bounded algebraic relation or keeps the spanning property, deducible
from the specialization alternative.
-/

import P.Arithmetic.S.SpecializationNonvanishingAlternativePart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

def IsStablyMinimal {F K γ : Type} [Field F] [Field K] [Algebra F K] {s : ℕ} (c : γ → F) (T : Fin s → K) (Θ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Prop :=
  ∀ (δ : Type) (d : δ → F), Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ Sum.elim c d) T Θ
    (W.map (rename (Sum.map Sum.inl id)).toRingHom)

def SpanningSpecializationAlternative (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F γ σ : Type) [Field F] [NumberField F] [Fintype γ]
  [Fintype σ] [DecidableEq σ] (s r g : ℕ) (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ)
  (c : γ → F) (t : Fin s → F) (ϑ : F) (H : ℝ) (K : Type) [Field K] [Algebra F K] (T : Fin s → K) (Θ : K),
  card σ + r ≤ a → 𝒮.Size2 ρ g → 1 ≤ H → (∀ k, ht (c k) ≤ H) → 𝒮.Regular2 c t ϑ → AlgebraicIndependent F T →
  evalCoeffPoly (algebraMap F K ∘ c) T Θ 𝒮.W = 0 → IsStablyMinimal c T Θ 𝒮.W →
  ∀ (E : Type) [Field E] [Algebra F E] (z : Fin (card σ) → γ → F) (t₀ : Fin s → E) (hRatePos : E) (h : ℝ),
    (∀ b k, ht (z b k) ≤ h) → 𝒮.Regular2 (algebraMap F E ∘ c) t₀ hRatePos →
    𝒮.TangentDirectionsSpan (algebraMap F E ∘ c) t₀ hRatePos (fun b k => algebraMap F E (z b k)) →
      HasBoundedRelation (G g) (G g * (H + |h|)) t ∨ 𝒮.TangentDirectionsSpan c t ϑ z

def SpanningAlternativeOfSpecialization : Prop := MonicRelationVanishingTransfer → ∀ a G, IsGrowthFunction a G → NonvanishingOrSmallAuxPolynomial G^[3] →
  SpanningSpecializationAlternative a G^[4]
end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
