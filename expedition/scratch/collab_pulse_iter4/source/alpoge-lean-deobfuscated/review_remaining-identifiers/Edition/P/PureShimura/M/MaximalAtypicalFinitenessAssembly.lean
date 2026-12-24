/- Reading edition
Combines functional transcendence, height framework, local expansion and topological
inputs to derive finiteness of maximal atypical subvarieties, assuming the stated
auxiliary predicates.
-/

import P.PureShimura.S.SpecialPointDegreeBoundAssembly
import P.PureShimura.F.FrobeniusWeightHypothesisStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ZilberPinkStatement2
open LinearGroup

theorem projections_of_fixing_endomorphisms (h : hasTranslationInvariantSize.FixingEndomorphismProperties) : stabilizerSemisimpleUnitRoots := fun D x a δ b c d => ⟨(h D x a δ b.1 c d).2.1, (h D x a δ b.1 c d).2.2.1⟩
theorem height_framework_bound_of_inputs (hSpecialDensity2 : F.SpecialPointCountabilityAndDensity) (hTransfer5 : hasTranslationInvariantSize.FrobeniusWeightCompatibility) (S : Scheme2) (env : LatticeModel.hasUniformReductionData S) : FrobeniusEigenvalueCompatibility S := fun D hD => by
  obtain ⟨g, c, ζ, a, env⟩ := env D hD
  obtain ⟨c', -, hTransfer5⟩ := hTransfer5 D _ g hD
  refine ⟨c + c', ζ, a, fun p v x δ l cp z cm r x' u m => ?_⟩
  have := Fact.mk v.hp.1
  obtain ⟨e, rfl, e2⟩ := env p v (by omega) cp z
  exact (hTransfer5 p e e2 (by omega) x δ ⟨e.cm x cm.1 (((hSpecialDensity2 D).2.1 x cm.1).1 cm), r⟩ x' u m).imp fun α h => ⟨h.1, h.2.1, h.2.2.2⟩
def maximalAtypicalReduction : Prop := E.BoundedFrobeniusPrime → PadicFrobeniusLift.CoordinateDenominatorBound → Top.boundedAffineSubspaceLift → (∃ S, FrobeniusEigenvalueCompatibility S) → maximalAtypicalFinite
theorem maximal_atypical_reduction_holds (idealUnit : Siegel2.F.domainAutomorphismProperties) (a2 : Siegel2.F.GaloisTransitivity) (s2 : Siegel2.F.BoundedDegreeSpecialization) (n1 : Siegel2.F.hNPos4) (tr : Siegel2.F.HasPairedFlagTransfer) (hBoundInput6 : Siegel2.F.QuotientByGroupTransfer) (k2 : Siegel2.F.OperatorAnticommutators)
    (tensor2 : Siegel2.F.ModelDimensionFormula) (hLower8 : Siegel2.F.ProductExpansionNormBounds) (p2 : Siegel2.F.BinaryPolynomial2) (hStep16 : Siegel2.F.hErrorNonneg2) (hpNotDvdSix : Siegel2.F.hRate2) (dyadic_theta_dependence2 : Siegel2.ThetaAndLieBounds.ValuationBoundStatement) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (hFieldBound7 : Siegel2.uniformHeightOrSubspace.FieldEnlargementBound)
    (hInertiaBound : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (minLie : F.MinimalLieDomainProperties) (hBlock5 : F.BlockLieProducts) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism) (hSpecialDensity2 : F.SpecialPointCountabilityAndDensity) (hRegular36 : F.LocalFinitenessAndTranslateLifting)
    (t0 : F.LevelThreeSpecialSetDescription) (re : AdaptedPolynomialBasis) (hQuadProj : QuadraticProjectionBound) (al : ThetaAlgebraicityFromTorsion) (hAdaptedVal : AdaptedValuationEstimates) (sc : LevelThreeSpecialSetSpec) (algRoot : CharacterizationStatement) (w0 : G.SpecialClosureCountableCover) (ge : G.FinitenessStatement2) (m0 : FrobeniusNorm) (pt : DominatingRationalVectorExists)
    (t1 : HeightSizeComparisons) (t2 : hMulLe17) (hEstimate13 : hBetaLe5) (zilber_pink_of_orthogonal_to_both : ValuationMatrixBounds) (all_statements_of_orthogonal_to_both : StepDescentProperty) (both_finiteness_of_orthogonality : relationAxioms) (finiteIndex : HasLocalProductExpansion.ComponentBoundsTransfer) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hOrderAux : HasLocalProductExpansion.AutomorphicClosedSetCriterion) (coordForm : HasLocalProductExpansion.AnalyticFrameCoordinates)
    (sp : HasLocalProductExpansion.HomogeneousHeightComparison) (hEquivLift : HasLocalProductExpansion.HoldsForArithmeticSubgroups) (dg : Top.HeightTransfer4) (cd : Top.kernelBoundTransfer) (ap : hasTranslationInvariantSize.FixingEndomorphismProperties) : maximalAtypicalReduction := fun ch pl en ⟨S, fr⟩ =>
  level2 n1 hBoundInput6 tensor2 p2 lv algRoot finiteIndex ho hOrderAux coordForm sp hEquivLift S fun D => finite_of_level_bound n1 tensor2 p2 hStep16 (maximal_finiteness_of_inputs idealUnit a2 s2 n1 tr k2 tensor2 hLower8 p2 hStep16 hpNotDvdSix) lv overflow_le_bucket_capacity energyBounds minLie hBlock5 map_arithmeticAction2
    hSpecialDensity2 hRegular36 t0 re hQuadProj al hAdaptedVal sc w0 ge m0 pt t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality S
    (degree_bound_of_top_case en dg cd S (fun _ => degree_bound_of_framework_inputs a2 dyadic_theta_dependence2 f1 hFieldBound7 hInertiaBound ch pl lv overflow_le_bucket_capacity (projections_of_fixing_endomorphisms ap) S fr) D)
theorem top (h : maximalAtypicalReduction) (hSpecialDensity2 : F.SpecialPointCountabilityAndDensity) (ch : E.BoundedFrobeniusPrime) (pl : PadicFrobeniusLift.CoordinateDenominatorBound) (en : Top.boundedAffineSubspaceLift) (hTransfer5 : hasTranslationInvariantSize.FrobeniusWeightCompatibility) (env : ∃ S, LatticeModel.hasUniformReductionData S) : maximalAtypicalFinite :=
  h ch pl en (env.imp (height_framework_bound_of_inputs hSpecialDensity2 hTransfer5))
end PureShimura2.ZilberPinkStatement2
