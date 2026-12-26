/- Reading edition
Packages the forward-step transfer, the growth-to-adjunction statement, and a final
assembly showing that the listed auxiliary hypotheses together yield the point bounds
statement for algebraic systems.
-/

import P.Arithmetic.S.SpanningSpecializationAlternativePart2
import P.Arithmetic.R.RationalTangentSystemRegularityPart2

namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses

def ForwardStepTransfer : Prop := Main7.SubstMap.RegularSystemExtension → ∀ a G G', ForwardStep a G G' → QuotientHeightBound G →
  boundedAlgebraicRelation a G → EffectiveMonicGeneratorExists a G → BoundedInverseAtRoot G → divisorHeightBound a G → KernelGeneratorAlternative a G'

end ArithmeticCore.PointBounds2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

def BoundedStablyMinimalRelation (a : ℕ) (G : ℕ → ℕ) : Prop := ∀ (F K γ : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s g : ℕ) (c : γ → F) (T : Fin s → K) (Θ : K) (W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (H : ℝ),
  s ≤ a → card γ ≤ g → W.Monic → UnivariateCoefficientBound g W → 1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T →
  evalCoeffPoly (algebraMap F K ∘ c) T Θ W = 0 → Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ c) T Θ W →
    ∃ (δ : Type) (_ : Fintype δ) (d : δ → F) (W₁ : Polynomial (MvPolynomial ((γ ⊕ δ) ⊕ Fin s) ℤ)),
      W₁.Monic ∧ card δ ≤ G g ∧ UnivariateCoefficientBound (G g) W₁ ∧ (∀ k, ht (d k) ≤ G^[3] g * H) ∧
      evalCoeffPoly (algebraMap F K ∘ Sum.elim c d) T Θ W₁ = 0 ∧
      Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ Sum.elim c d) T Θ W₁ ∧ IsStablyMinimal (Sum.elim c d) T Θ W₁

def GrowthImpliesBoundedAdjunction : Prop := ∀ a G, IsGrowthFunction a G → QuotientHeightBound G → divisorHeightBound a G → BoundedStablyMinimalRelation a G

def PointBoundsFromHypotheses : Prop := MonicRelationVanishingTransfer → MappedSolutionTransfer → (∀ G, QuotientHeightBound G → SpecializedRelationHeightBound G) →
  StandardOfGenericPoint → RationalTangentRegularity → ScaledEmbeddingTangentIdentity → GrowthImpliesBoundedAdjunction → SpecializationOfInverseAndQuotientBounds → SpanningAlternativeOfSpecialization →
  ArithmeticCore.PointBounds2.ForwardStepTransfer

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
