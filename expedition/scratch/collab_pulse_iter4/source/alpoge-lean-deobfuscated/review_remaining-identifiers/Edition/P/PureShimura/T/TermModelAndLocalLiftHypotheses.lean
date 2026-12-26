/- Reading edition
Defines the term model structure linking a Lie lattice to a torus and Cartan data,
together with hypotheses about local valuation rings, square root lifting, integral matrix
descent, and Galois torus approximation.
-/

import P.PureShimura.R.ReductionDataForFrobeniusAdmissibleGauges
import P.PureShimura.C.CartanWeightsAndSurjections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.coordDiff
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra PureShimura2.LT.A LatticeModel
open Transfer4 (WeightedLieData)
open SecondAuxIndex (selectCoordinateBlock torusElement2)
open normProduct (ratMatrixToComplex translateWitt)

structure termModel (D : Datum2) (𝔱 : RationalSubspace D.n) {l : ℕ} (H : WeightedLieData D.n l) (P : SquareMatrix D.n ℂ) : Prop where
  hundred_le_lam : normProduct.IsAdaptedSelfCentralizingSubspace D D.y₀ 𝔱
  σ : Std H
  un : IsUnit P
  hm : ∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P
  isActiveSlot : ∀ x, P *ᵥ x ∈ degreeBlock 𝔱 ↔ x ∈ zeroWeightSpace H
  sj : ∀ σ : IsIntegralAutomorph, IsCompatibleProjection H H (P⁻¹ * P.map σ)
def TermModelForAllData : Prop := ∀ D C (g : DominatesLogIterates D C), termModel D g.𝔱 g.H₀ g.P₀
def ChartStatements : Prop := ∀ D 𝔱 l (H : WeightedLieData D.n l) P, Top.IsVariableOrZero D → termModel D 𝔱 H P → ∀ o, H.wt o ≠ 0 →
  (∃ σ, B D.L (permutationTags D.y₀) (S σ (P *ᵥ basisVec3 o)) ≠ 0) ∧ ∃ W, SupportingConsequences D.L W ∧ P *ᵥ basisVec3 o ∈ W ∧ ∀ σ,
    (∃ o', ∃ c : ℂ, (o' = o ∨ H.wt o + H.wt o' = 0) ∧ S σ (P *ᵥ basisVec3 o) = c • P *ᵥ basisVec3 o') ∨ ∀ z ∈ W, B D.L (S σ (P *ᵥ basisVec3 o)) z = 0
def Sl2SpanTorusExists : Prop := ∀ D 𝔱 l (H : WeightedLieData D.n l) P s op m ν h rootIndex2, termModel D 𝔱 H P → CommutingSl2Family H s op m ν h → H.wt rootIndex2 ≠ 0 →
  B D.L (permutationTags D.y₀) (P *ᵥ basisVec3 rootIndex2) ≠ 0 → (∀ a, (∃ o ∈ s, a = o ∨ a = op o) ↔ ∃ σ : IsIntegralAutomorph, (P⁻¹ * P.map σ) a rootIndex2 ≠ 0) →
  ∃ T, normProduct.isAdaptedTripleBlock D.y₀ 𝔱 T ∧ degreeBlock T = Submodule.span ℂ {v | ∃ o ∈ s, v = P *ᵥ h o ∨ v = P *ᵥ basisVec3 o ∨ v = P *ᵥ basisVec3 (op o)}
def LocalRingLiftAxioms : Prop := (∀ a : ℂ, IsAlgebraic ℚ a → ∃ c, ∀ p (e : Loc p), c < p → ∃ w, (e.ι w : ℂ) = a) ∧ ∀ p (e : Loc p), 2 < p →
  (∀ w (k : ℕ), e.frobeniusOnValuationRing w = w → ∃ z : ℤ, (p : e.W) ^ k ∣ w - z) ∧
  (∀ (s₀ d : e.W) (s : ℂ), IsUnit s₀ → (p : e.W) ∣ d - s₀ ^ 2 → s ^ 2 = e.ι d → ∃ w, (e.ι w : ℂ) = s ∧ ((p : e.W) ∣ w - s₀ ∨ (p : e.W) ∣ w + s₀)) ∧
  ∃ ζ : e.Wˣ, e.frobeniusOnValuationRing ζ = ζ⁻¹.1 ∧ ∀ k : ℤ, ¬ (p + 1 : ℤ) ∣ k → IsUnit ((ζ ^ k).1 - 1)
def IntegralFixedMatrixDescends : Prop := ∀ (D : Datum2) p (v : normProduct.Place2 p) (g g' : SquareMatrix D.n ℂ), ∀ y ∈ D.X, p.Prime → L.harm D.L g → g * g' = 1 → (∀ σ : IsIntegralAutomorph, g.map σ = g) →
  g *ᵥ permutationTags y = permutationTags y → (∀ i j, g i j ∈ v.V ∧ g' i j ∈ v.V) → ∃ θ, ratMatrixToComplex θ = g ∧ SubmoduleModel D p θ ∧ translateWitt θ y = y
def LocalIntegrality2 : Prop := forAllLargePrimeData fun {D _ p _} e _ => (∃ P P' : SquareMatrix D.n e.W, netParams e P = e.P₀ ∧ netParams e P' = e.P₀⁻¹) ∧ ∀ (J : Set (Fin D.n)) (x : Vec2 D.n e.W) (k : ℕ),
  (∀ (σ : IsIntegralAutomorph) i j, (e.P₀⁻¹ * e.P₀.map σ) i j ≠ 0 → (i ∈ J ↔ j ∈ J)) → (∀ i, e.frobeniusOnValuationRing (x i) = x i ∧ (i ∉ J → x i = 0)) →
  ∃ (a : Vec2 D.n ℚ) (x' : Vec2 D.n e.W), permutationTags (countable_algebraicClosure_rat a) = (e.P₀ *ᵥ fun i => (e.ι (x' i) : ℂ)) ∧
    ∀ i, e.frobeniusOnValuationRing (x' i) = x' i ∧ (i ∉ J → x' i = 0) ∧ (p : e.W) ^ k ∣ x' i - x i
def GaloisEquivThetaRatios : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ ν (z : e.Wˣ) (k : ℕ), e.frobeniusOnValuationRing z = z → ∃ (θ : SquareMatrix D.n ℚ) (u : Fin e.l₀ → e.Wˣ), SubmoduleModel D p θ ∧
  translateWitt θ D.y₀ = D.y₀ ∧ ratMatrixToComplex θ * e.P₀ = e.P₀ * netParams e (torusElement2 e.H₀ u) ∧ (∀ k, e.frobeniusOnValuationRing (u k) = u k) ∧ ∀ w, (p : e.W) ^ k ∣ (selectCoordinateBlock u w).1 - (z ^ (w ⬝ᵥ ν)).1 ∧
    ((∀ (σ : IsIntegralAutomorph) V, IsWeightVector e.H₀ e.H₀ (e.P₀⁻¹ * e.P₀.map σ) V → (w ᵥ* V) ⬝ᵥ ν = 0) → selectCoordinateBlock u w = 1)
def GaloisTorusImplication : Prop := boundedFiberWitnesses → TermModelForAllData → GaloisEquivThetaRatios → FrameTorusTranslations

end PureShimura2.FrobeniusChartsAndTransfer.coordDiff
