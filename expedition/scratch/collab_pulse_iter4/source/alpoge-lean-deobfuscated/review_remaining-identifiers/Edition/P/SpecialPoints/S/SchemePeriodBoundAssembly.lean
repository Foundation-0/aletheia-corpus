/- Reading edition
Combines valuation matrix bounds, Galois descent and growth inputs to prove a uniform
scheme period bound for the next scale, then derives the height-or-subspace statement.
-/

import P.SpecialPoints.G.GroundScaleGrowthAndExpansion
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.I.IntegralDescentBoundStatements
import P.PureShimura.H.HeightOrSubspaceExplicitBounds

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2
variable {F : Sc} {S : Scheme2}
def orbitTransitivityUpToScale : Prop := ∀ (S : Scheme2) D, H.PowerValuesCommuteWithCells (S.C D)
theorem budget {D : Datum2} {R : ℕ} (s : isBoundedDatum D R) : Setup6.SizeAtMost2 D R := ⟨s.2.1.1, fun i j k => by have := s.2.1.2 i j k; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
theorem hBounds2 (g : MonotoneWithAckermannLowerBound F) (n : ExplicitInequalities2 F S) (a : ValuationMatrixBounds.QuadraticFormGrowthAtPeriodPoints F) (b : ValuationMatrixBounds.ProjectiveThetaImageInvariance F) (c : ValuationMatrixBounds.AnalyticDiscDistortionBound F) (d : ValuationMatrixBounds.growthProp F S) (e : Ackermann2.uniformThetaSelfBound F S) (f : PureShimuraBounds2.uniformKernelLevelBound F S)
    (z : Z.uniformIntegralSizeFromHeight F S) (m : X.uniformCoordinateSystemBound F S) : X.uniformSchemePeriodBound (hxPolar F) S := fun D R s => by
  have t := domain_bound_ground_iterate g s 97
  rw [iterate99_unfold_twice]
  generalize F^[97] R = Q at t
  have u := isBoundedDatum_mono t (le_ground_apply g Q)
  have v := isBoundedDatum_mono u (le_ground_apply g _)
  exact ⟨⟨v.1, budget v, (a D _ _ u le_rfl).2.1, fun y h => ((b D _ _ u le_rfl).1 y h).2.2, _, le_rfl, c D _ _ u le_rfl⟩,
    (Nat.add_le_add_right (n.nm D 3 Q t (logT_three t.1)).r 2).trans (hPoly2 g _), e D _ u, ⟨_, le_rfl, d D _ _ u le_rfl⟩, ⟨_, le_rfl, f D _ u⟩,
    ⟨_, le_rfl, z D _ u⟩, m D _ u⟩
theorem ht (h : H.algebraicRelationHeightBound) (g : MonotoneWithAckermannLowerBound F) (i : X.uniformSchemePeriodBound F S) : PureShimuraBounds2.uniformHeightOrSubspace (hxPolar F) S := fun D R s => PureShimura2.FinitenessEstimates.encodedChartWitness.heightOrSubspace_mono (h S D _ (i D R s)) (ack_iterates_apply_le_iterate99 g)
end PureShimuraBounds2.J
