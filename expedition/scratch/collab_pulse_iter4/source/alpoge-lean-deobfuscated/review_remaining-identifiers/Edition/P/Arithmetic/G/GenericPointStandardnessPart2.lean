/- Reading edition
Defines propositions on specialising vanishing for minimal monic polynomials, transferring
regularity across subrings, height control of nonvanishing points, and standardness of a
scaled embedding from a generic tangent point.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Vojta.R.RationalTangentAndSpanningConditionsPart2

noncomputable section
namespace ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
open MvPolynomial NumberField StatementData ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.FourPointHypotheses.RationalTangentConditions
open ArithmeticCore.V.Main7.SubstMap (subst)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt height2)
open Fintype (card)

def MonicRelationVanishingTransfer : Prop := ∀ (F γ ι K S : Type) [Field F] [Field K] [Algebra F K] [CommRing S] [Algebra F S]
  (c : γ → F) (T : ι → K) (Θ : K) (W P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), AlgebraicIndependent F T →
  W.Monic → Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ c) T Θ W → evalCoeffPoly (algebraMap F K ∘ c) T Θ W = 0 →
  evalCoeffPoly (algebraMap F K ∘ c) T Θ P = 0 → ∀ (t : ι → S) (θ : S), evalCoeffPoly (algebraMap F S ∘ c) t θ W = 0 →
    evalCoeffPoly (algebraMap F S ∘ c) t θ P = 0

def MappedSolutionTransfer : Prop := ∀ (F γ ι K : Type) [Field F] [Fintype ι] [DecidableEq ι] [Field K] [Algebra F K]
  (A : Subring K) (φ : A →+* F) (c : γ → F) (growthBound5 : γ → A), (∀ k, (growthBound5 k : K) = algebraMap F K (c k)) →
  (∀ k, φ (growthBound5 k) = c k) → ∀ (T : Finset ι) (ρ : ι → MvPolynomial (γ ⊕ ι) ℤ) (xA : ι → A) (x : ι → F),
  (∀ l, φ (xA l) = x l) → (∀ i ∉ T, aeval (fun l => (xA l : K)) (subst c (ρ i)) = 0) →
  IsRegularSystemAt T (fun i => subst c (ρ i)) x → IsRegularSystemAt T (fun i => subst c (ρ i)) fun l => (xA l : K)

def SpecializedRelationHeightBound (G : ℕ → ℕ) : Prop := ∀ (F γ K : Type) [Field F] [NumberField F] [Fintype γ] [Field K]
  [Algebra F K] (s N : ℕ) (c : γ → F) (T : Fin s → K) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (t : Fin s → F),
  Bounded2 N q → evaluationHom2 (algebraMap F K ∘ c) T q ≠ 0 → evaluationHom2 c t q = 0 →
    HasBoundedRelation N (G N * (1 + ∑ k, ht (c k))) t

def StandardOfGenericPoint : Prop := ∀ (F γ σ K : Type) [Field F] [Fintype γ] [Fintype σ] [DecidableEq σ] (s r : ℕ)
  [Field K] [Algebra F K] (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (c : γ → F)
  (e : Fin s ↪ σ) (x' : σ ⊕ Fin r → K) (outerShift : K), AlgebraicIndependent F (fun j => x' (.inl (e j))) →
  Derivations2.IsMinimalForEvaluation (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.W →
  evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.W = 0 →
  evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.B ≠ 0 →
  (∀ l, evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) outerShift 𝒮.B * x' l =
    evalCoeffPoly (algebraMap F K ∘ c) (fun j => x' (.inl (e j))) outerShift (𝒮.A l)) →
  (∀ i, aeval x' (ρ i) = 0) → 𝒮.IsStandard ρ c e

end ArithmeticCore.ExtendedVars.PointBounds2.PointBoundReduction
