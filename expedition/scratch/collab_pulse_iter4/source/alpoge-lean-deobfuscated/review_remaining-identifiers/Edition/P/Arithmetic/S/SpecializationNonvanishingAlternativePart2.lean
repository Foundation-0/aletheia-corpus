/- Reading edition
Defines a proposition that, under degree and height bounds, either a specialised point
satisfies a bounded algebraic relation or a polynomial nonvanishing at a generic point
stays nonvanishing.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Vojta.R.RationalTangentAndSpanningConditionsPart2
import P.Arithmetic.G.GenericPointStandardnessPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

def NonvanishingOrSmallAuxPolynomial (G : ℕ → ℕ) : Prop := ∀ (F γ : Type) [Field F] [NumberField F] [Fintype γ] (s g : ℕ)
  (W f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) (c : γ → F) (H : ℝ) (K : Type) [Field K] [Algebra F K]
  (T : Fin s → K) (Θ : K) (t : Fin s → F) (ϑ : F), card γ ≤ g → W.Monic → UnivariateCoefficientBound g W → UnivariateCoefficientBound g f →
  1 ≤ H → (∀ k, ht (c k) ≤ H) → AlgebraicIndependent F T → evalCoeffPoly (algebraMap F K ∘ c) T Θ W = 0 →
  Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ c) T Θ W → evalCoeffPoly (algebraMap F K ∘ c) T Θ f ≠ 0 →
  evalCoeffPoly c t ϑ W = 0 → HasBoundedRelation (G g) (G g * H) t ∨ evalCoeffPoly c t ϑ f ≠ 0

def SpecializationOfInverseAndQuotientBounds : Prop := MonicRelationVanishingTransfer → ∀ a G, IsGrowthFunction a G → BoundedInverseAtRoot G → QuotientHeightBound G → NonvanishingOrSmallAuxPolynomial G^[3]
end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
