/- Reading edition
Defines when a combined level datum is realized on a diagonal product of contexts, bounds
this realization, and states a paired analytic curve counting estimate that together with
base counting gives lifted counting estimates.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.Shimura.P.ProductSquaringOfApproximationData

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open PureShimuraBounds2 (isBoundedDatum)
open MixedShimura3.J (blockDiagonalPair)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable (F : ℕ → ℕ) (S : Scheme2)
def diagonalJoinRealizable {g : ℕ} (r : ℕ) (B B' : MixedDatum g) (B₂ : MixedDatum (g + g)) (e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n) {E₂ : Datum2}
    (e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n) (c : ℕ) : Prop := ∀ G : RationalSubspace E₂.n, ∃ U : RationalSubspace B₂.E.n,
  (∀ N y, E₂.TorsionMatrixCompatibility G y → E₂.PrimePowerOrbitLocalSpec G N → ∃ N' ≤ (N + 2) ^ c, B₂.E.PrimePowerOrbitLocalSpec U N') ∧
    ∀ 𝔥 (x : B.P r) (x' : B'.P r), IsAdmissibleExtension (B := B₂) (𝔥, U) (MixedShimura2.reindexedBlockDiagonal x.1 x'.1, LinearGroup.prob e x.2 x'.2) ↔ ExplicitAbc B B' e₂ 𝔥 G x x'
def DiagonalJoinBound : Prop := ∀ g r (B B' : MixedDatum g) (B₂ : MixedDatum (g + g)) e (E₂ : Datum2) e₂ R, LinearGroup.IsProductDatum (E := B₂.D) e → LinearGroup.IsProductDatum (E := E₂) e₂ → g ≤ R →
  IsBoundedContext B R → IsBoundedContext B' R → IsBoundedContext B₂ R → isBoundedDatum E₂ R → diagonalJoinRealizable r B B' B₂ e e₂ (F R)
def principalModelReductionFromInputs : Prop := ∀ F S, TenVarPoly F S → DiagonalJoinBound (PureShimuraBounds2.hxPolar F)
def PairedCurveCounting : Prop := On2 S 6 fun g M a _ R => ∀ (B₂ : MixedDatum (g + g)) (e₂ : Fin a.B.D.n ⊕ Fin a.B.D.n ≃ Fin B₂.D.n) (s : a.B.P a.r), LinearGroup.IsProductDatum e₂ →
  IsBoundedContext B₂ R → ZilberPink3.JordanSl2Decomposition s.1 → PureShimuraBounds2.LevelFunction a.B.D R s.2 → ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → B₂.L (a.r + a.r))
  (f : β → MvPolynomial (MixedShimura2.PreservesUpper g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, GrowthBounds.CoordDual Set.univ R (f k)) →
  (∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ PureShimuraBounds2.LevelFunction a.B.D R p.2 ∧ IsAdmissibleExtension (l p) (blockDiagonalPair e₂ s p) ∧ SizeAtMost2 (l p) N ∧
    ∀ k, eval (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ x : ℂ → a.B.P a.r, LocalModelGrowth x ∧ x 0 = p ∧ blockDiagonalPair e₂ s p ∈ pairedLocus (l p') (blockDiagonalPair e₂ s p') ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M) (x t)) (f k) = 0) ∧
    ∀ k, TorsionMatrixCompatibility k (blockDiagonalPair e₂ s p) → (∀ t ∈ Metric.ball (0 : ℂ) 1, blockDiagonalPair e₂ s (x t) ∈ pairedLocus k (blockDiagonalPair e₂ s p)) →
      Siegel2.HasTranscendenceDegreeAtMost (1 + hFinMod (k ⊓ l p') (blockDiagonalPair e₂ s p)) fun t => lexKey (x t)
def CountingEstimatesStep : Prop := ZilberPinkAssembly (fun F S => boundedProductDatum F ∧ DiagonalJoinBound F ∧ AnalyticCurveCounting F S ∧ PairedCurveCounting F S) LiftedCountingEstimates
end ShimuraComponentBounds
