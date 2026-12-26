/- Reading edition
States that admissible height and conductor data make the Jacobian system regular at the
point, and that this regularity determines scaled embedding derivative coordinates as
matrix entries divided by coordinates.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Vojta.R.RationalTangentAndSpanningConditionsPart2
import P.Arithmetic.S.SpecializationNonvanishingAlternativePart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

def RationalTangentRegularity : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A, IsTangentFrameAt 𝓛 c₀ x V A →
    IsRegularSystemAt (Finset.univ.map (leftIndexEmbedding 𝓛)) (fun i => subst c₀ (jacobianMatrix 𝓛 i)) x

def ScaledEmbeddingTangentIdentity : Prop := ∀ (F : Type) [Field F] [NumberField F] (σ : Type) [Fintype σ] [DecidableEq σ] (r : ℕ)
  (𝓛 : RationalPolynomialData σ r) (c₀ : 𝓛.γ → F) (x : σ ⊕ Fin r → F) V A (γ : Type) [Fintype γ] (𝒮 : ScaledEmbedding γ 𝓛.s (σ ⊕ Fin r))
  (c : γ → F) (j : 𝓛.γ → γ) (ϑ : F), c ∘ j = c₀ → IsTangentFrameAt 𝓛 c₀ x V A →
  𝒮.Regular2 c (fun i => x (.inl (𝓛.e i))) ϑ → 𝒮.coord2 c (fun i => x (.inl (𝓛.e i))) ϑ = x →
  (∀ (S : Type) [CommRing S] [Algebra F S] (t : Fin 𝓛.s → S) (θ : S), evalCoeffPoly (algebraMap F S ∘ c) t θ 𝒮.W = 0 →
    IsUnit (evalCoeffPoly (algebraMap F S ∘ c) t θ 𝒮.B) →
    let y := fun l => evalCoeffPoly (algebraMap F S ∘ c) t θ (𝒮.A l) * Ring.inverse (evalCoeffPoly (algebraMap F S ∘ c) t θ 𝒮.B)
    (∀ i, evaluationHom2 (algebraMap F S ∘ c) y (rename (Sum.map j id) (jacobianMatrix 𝓛 i)) = 0 ∨ i ∈ Set.range (leftIndexEmbedding 𝓛)) ∧
      ∀ i, y (leftIndexEmbedding 𝓛 i) = t i) →
  ∀ i l, 𝒮.logDeriv4 c (fun i => x (.inl (𝓛.e i))) ϑ (Sum.elim 0 (Pi.single i 1)) l = A i l / x l

def DerivativeCoordinatesOfRegularity : Prop := RationalTangentRegularity → ScaledEmbeddingTangentIdentity
end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
