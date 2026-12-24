/- Reading edition
States hypotheses on integral changes of basis having finitely many representatives,
compatibility with products, equivalence of closed sets under two coordinate systems, and
stability of subspaces under congruence elements.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.Shimura.R.ReductionStepStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix PureShimura2 MixedDatum
open Siegel2.F (coordForm)
def integralBaseChangeFinite : Prop := ForAllBoundedTuples fun _ r B => ∀ P (c : ℝ), 0 < c → ∃ (c' : ℝ) (F : Set (IntGL B.E.n × B.D.NilpotentConeData)), 0 < c' ∧ F.Finite ∧
  ∀ x : B.P r, MixedShimura2.IsReducedMixedPoint c x.1 → B.D.IntegralChangeOfBasis P c x.2 → ∃ p ∈ F, IntegralChangeOfBasis p.1 p.2 c' x
def integralChangeProduct : Prop := LinearGroup.ForAllThetaCoordinateModels fun D D' E e => ∀ P P' (c : ℝ), 0 < c → ∃ (Q : IntGL E.n) (c' : ℝ), 0 < c' ∧
  ∀ y y', D.IntegralChangeOfBasis P c y → D'.IntegralChangeOfBasis P' c y' → E.IntegralChangeOfBasis Q c' (LinearGroup.prob e y y')
def ClosedSetLevelIndependence : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ L M', 0 < L → M ∣ L → 0 < M' → M ∣ M' → ∀ r (B : MixedDatum g) (κ κ' : Type) [Fintype κ] [Fintype κ']
  (θ : Vec2 B.D.n ℝ → κ → ℂ) (θ' : Vec2 B.D.n ℝ → κ' → ℂ) 𝒯 blockFamily2, B.D.Base M θ 𝒯 → B.D.Base M' θ' blockFamily2 → ∀ W,
    Siegel2.F.Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) W ↔ Siegel2.F.Closed2 (B.X r) (coordForm (stateAt (MixedShimura2.co L) θ')) W ∧ levelOrbit M W = W
def closedSetEquivalence : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ W, IsArithmeticSubgroup D μ₀ Γ → (Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W ↔
  Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D.trivialValue2 μ₀ Γ) W ∧ MixedShimura2.hull2 (Eqv D Γ) W = W)
def congruenceStabilizesSubspaces : Prop := ∀ (D : Datum2) y, ∀ γ ∈ D.level2 3, (∀ (n : ℕ) (x : Fin n → SquareMatrix D.n ℤ) V, D.IsMinimalLie V y → FinitenessEstimates.Stab (FinitenessEstimates.DomainSizeBound y y) (Set.range x) →
    (∀ a ∈ D.pp y, a ∈ project2 V ↔ ∀ z : SquareMatrix D.n ℝ, (∀ i, Commute (FinitenessEstimates.toReal2 (x i)) z) → FinitenessEstimates.DomainSizeBound a a z = 0) →
    (∀ i, FinitenessEstimates.toReal2 (γ.1 * x i * (γ⁻¹).1) ∈ FinitenessEstimates.realSpan3 (Set.range x)) → V.map (castMap2 γ).mulVecLin = V) ∧
  ∀ v w, DoubleBracketRelation D y v w → DoubleBracketRelation D (act2 γ y) (γ.1 * v * (γ⁻¹).1) (γ.1 * w * (γ⁻¹).1)
end MixedShimura3
