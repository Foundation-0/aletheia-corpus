/- Reading edition
Combines the many analytic, arithmetic and theta-function hypotheses to prove, for every
genus, level and rank, the explicitly indexed uniform bound statement under the given
layered size hypothesis.
-/

import P.MixedShimura.E.ExplicitImaginaryPartGrowthBounds
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.SpecialSubvarieties.L.LieAlgebraSizeHeightStatement

set_option autoImplicit false
namespace MixedShimura2.UniformizationLift
open Siegel2 MixedShimura2.Special2 ZilberPink3

theorem uniform_bound_all_levels (hSum8 : AnalyticUniformization.hLambdaBounds) (hAuxInput12 : AnalyticUniformization.ActionCocycleIdentities) (hStep53 : AnalyticUniformization.hJCube) (c0 : AnalyticUniformization.ArithmeticComputability) (ci : AnalyticUniformization.InverseFunctionTheorem2) (c2 : AnalyticUniformization.LevelFourPeriodicVectorsFixed) (p1 : FrobeniusProjectiveFiltration.hMulBound6)
    (guardedPhi : FrobeniusProjectiveFiltration.ResiduePowerLifting) (h3 : FrobeniusProjectiveFiltration.MinpolyLiftBound) (re : uniformHeightOrSubspace.SmallRelationTransfer) (frameEquations : uniformHeightOrSubspace.BoundedDefiningPolynomialsExist) (op : uniformHeightOrSubspace.boundedRationalInteriorBall) (hComp11 : ThetaAndLieBounds.hTwoLeShift) (hSizeBound9 : GrowthBounds.ReducedEntryBoundFromIntegralSize)
    (f2 : ThetaMatrixArithmetic.BinaryField) (c1 : ThetaMatrixArithmetic.PointMorphisms) (X : B.ThetaTransformationHypotheses) (hAuxRel2 : ProductCompatibilityStatement) (hgZero2 : UniformThetaBoundsAndRelations) (hq : ∀ g M, 0 < M → ∀ U, U ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover U)
    (polynomial_cut_statement_holds : BoundedThetaChartEquations) (lc : ZilberPink3.L.lieSizeHeightBound2) :
    ∀ g M, logT 8 g M → ∀ r R, layeredSizeAtMost g r M R → LambdaSystemBound g r M (GrowthBounds.E 42 R) := fun g M lv r R hTowerInput => by
  have hLevelSix : logT 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (GrowthBounds.E_mono_index (by norm_num) _)).trans lv.2⟩
  have hR : GrowthBounds.ScaleAtLeast65536 R := (hgZero2 g M hLevelSix).pure.1.1.hundred_le_lam.mono hTowerInput.1
  refine uniform_bound_of_hypotheses hSum8 hAuxInput12 hStep53 c0 ci c2 p1 guardedPhi h3 re frameEquations op hComp11 hSizeBound9 f2 c1 X hAuxRel2 (hgZero2 g M hLevelSix) (hq g M lv.1) polynomial_cut_statement_holds hLevelSix hTowerInput ?_
  rw [← GrowthBounds.E_comp 40 1]
  exact lc _ M lv.approximable_level_step_sub_inv _ _ ⟨GrowthBounds.le_E_of_le 1 hTowerInput.1, (add_add_add_comm g g r r).trans_le (ZilberPink3.R.add_le_E_one hR hTowerInput.2 hTowerInput.2)⟩
end MixedShimura2.UniformizationLift
