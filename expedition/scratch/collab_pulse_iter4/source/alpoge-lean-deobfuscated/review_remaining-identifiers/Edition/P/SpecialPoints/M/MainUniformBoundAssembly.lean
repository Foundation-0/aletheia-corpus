/- Reading edition
Combines the many intermediate analytic, algebraic and growth hypotheses with a suitable
growth function to deduce the uniform Ackermann-type main bound.
-/

import P.SpecialPoints.L.LieFrameReductionArguments
import P.SpecialPoints.A.AlgebraicPeriodCoordinateModels
import P.SpecialPoints.E.ExplicitTowerBoundsProof
import P.SpecialPoints.S.SubspaceHeightBounds
import P.SpecialPoints.I.IntegralSubdatumAndProducts

set_option autoImplicit false
namespace PureShimuraBounds2.Q
open PureShimura2 PureShimuraBounds2.J PureShimuraBounds2.K

theorem related_result_of_reduction_inputs (lv : PureShimura2.F.CanonicalHeights2) (overflow_le_bucket_capacity : PureShimura2.F.SpecialLieStructure) (sp : LinearGroup.BoundedSymplecticDiagonalization) (fr : HasLocalProductExpansion.LocalStructureStatement) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (nu : HasLocalProductExpansion.NumericalBounds) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion)
    (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates) (algRoot : CharacterizationStatement) (exists_bezout_on_zero_locus : B.HasBoundedEqualityExpansion) (n1 : Siegel2.F.hNPos4) (scaleChain : PureShimuraBounds2.F.SpecialStructureSpec) (fa : PureShimuraBounds2.F.OptimalFinitenessFromThetaBounds) (F : ℕ → ℕ) (g : StrongGrowth F)
    (re : AdaptedPolynomialBasis (hxPolar (hxPolar (hxPolar F)))) (ok : ReductionInputs (hxPolar (hxPolar (hxPolar (hxPolar F))))) : EffectiveImportedModelExistence :=
  have g1 := ground_iterate99 g.toMonotoneWithAckermannLowerBound
  have g2 := ground_iterate99 g1
  have hIterTowerBound : StrongGrowth (hxPolar (hxPolar (hxPolar F))) := ⟨ground_iterate99 g2, fun R => (g.hAtZero3 R).trans ((ground_le_iterate99 g.toMonotoneWithAckermannLowerBound R).trans ((ground_le_iterate99 g1 R).trans (ground_le_iterate99 g2 R)))⟩
  PureShimuraBounds2.F.TowerBounds.explicit_tower_bounds_holds scaleChain fa (composeLeft lv coordForm exists_bezout_on_zero_locus n1) _ ok (PureShimuraBounds2.F.period_coordinates_satisfy_domain_of_growth lv fr ho ch nu hOrderAux everyAtom.algebraic_height_properties everyAtom.kerFixedField (everyAtom.right_base_of_compatible_forms ℂ) everyAtom.defectIdeal _ hIterTowerBound)
    (frameEquations lv coordForm exists_bezout_on_zero_locus algRoot hOrderAux _ hIterTowerBound re (ignoreExtra overflow_le_bucket_capacity sp _ g2 (LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq ⟨g1, fun _ => le_rfl⟩)
      (LatticeExpressionJoinBound.TransferLemmas.bounded_subdatum_basis (LatticeExpressionJoinBound.linear_systems_have_bounded_solutions g1.le) ⟨g1, fun _ => le_rfl⟩ (LatticeExpressionJoinBound.PeriodDomainPowers.hSignSq ⟨g.toMonotoneWithAckermannLowerBound, fun _ => le_rfl⟩))))

end PureShimuraBounds2.Q
