/- Reading edition
Defines propositions asserting that heights of ratio values propagate between points, that
power series coefficients of integral functions have bounded height, and that integral
elements lie in subgroups of bounded index.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3
variable (F : ℕ → ℕ)
def DiscreteValueAndLogHeightBounds : Prop := ForAllBoundedModels fun T m R => ∀ (ξ x : T.X) (g h : T.R), GeneralPosition2 ξ → h ∈ T.fixedPoints m.Γ → T.ev x h ≠ 0 →
  firstRadius ℂ R (hCrossIntegral m ξ) (T.ev ξ g / T.ev ξ h) → firstRadius ℂ (F R) (hCrossIntegral m x) (T.ev x g / T.ev x h)
def AnalyticRelationPropagation : Prop := ForAllBoundedModels fun T m R => ∀ x I τ f b, HasBoundedAlgCoords m R x → T.ev x (m.z (I 0) * m.J I) ≠ 0 → InputCodeIndex m x I τ → IsBoundedIntegral m R f →
  flagWeightsSatisfy (F R) (MvPowerSeries.coeff (.single b 1) (τ f))
def IntegralFamilyStabilizerIndexBound : Prop := ∀ (T : AuxiliaryBounds) (m : T.termModel) R (E : Finset T.R), (∀ f ∈ E, IsBoundedIntegral m R f) →
  ∃ A, Lattice3.logT m A ∧ (∀ f ∈ E, f ∈ T.fixedPoints A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card

end PureShimuraBounds2.M
