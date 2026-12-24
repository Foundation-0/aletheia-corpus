/- Reading edition
Combines embedding, domain, arithmetic, algebraic and scheme hypotheses with the
Zilber–Pink assumption to derive the direct, shared and terminal statements together.
-/

import P.Shimura.M.MainTheoremAssembly
import P.Shimura.Z.ZilberPinkMainAssembly
import P.Shimura.L.LieSliceDefinabilityTransfer
import P.Shimura.P.ProductLocusClosureAndJacobianControl
import P.Shimura.S.SubvarietyStatementAssembly

set_option autoImplicit false
namespace MixedShimura3.C
open PureShimura2

theorem direct_shared_and_terminal_of_zp (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) (heights_statement_holds : FormCharacterization) (trace_mul_neg : frameTransportUnderBasisChange) (l1 : SpecialSubvarietyAxioms) (routing_lower_bound : SpecialLocalParametrization) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (local_finiteness_of_translates : LocalFinitenessOfTranslates) (slotDegree : ProductCompatibility4) (stateAt : ProductModelCriterion)
    (quadratic_limit_of_bounded_defect : CoordinateComparisonAndActionGraphs) (w0 : FamilyCriterionAndCountableCover) (emb : coordinateEmbeddingExists) (dom : embeddingDomainCorrespondence) (aut : domainAutomorphismProperties) (closed_iff_and_separation : formClosureAndSeparation) (grp : compatibleLevelsExist) (coordinate_closed_implies_growth_closed : CoordinateClosedImpliesGrowthClosed) (hPrimeCase : FormClosedImpliesCoordinateClosed) (mod : ProductModelAndOrbitCriterion) (alg : SliceSubvarietyAndDimension)
    (S : Scheme2) (sp : SchemeSpecializationData S) (hSchemeProp : SpecialSetConclusion S) (zp : ZilberPink2) : graphZilberPink ∧ maximalAtypicalFinite ∧ heckeDenseIsWeaklySpecial :=
  main_theorems_of_inputs a x y trace_mul_neg l1 w0 emb dom aut closed_iff_and_separation grp coordinate_closed_implies_growth_closed hPrimeCase mod alg (LiePairRepresentation.slice_definability_transfer a)
    (Sc.main_statement_of_inputs5 a x (LocalUniformization.anchor a) heights_statement_holds trace_mul_neg local_finiteness_of_translates quadratic_limit_of_bounded_defect alg aut grp (PeriodFrames.den a x aut) (PeriodFrames.assemble_polynomial_frame_result a x aut) (PeriodFrames.imag_part_invariant_aut a aut) closed_iff_and_separation emb) S
    (T.jacobian_control_of_inputs a x y routing_lower_bound trace_mul_neg l1 exists_singleton_norm_lower_bound slotDegree stateAt mod quadratic_limit_of_bounded_defect alg w0 S sp hSchemeProp) zp

end MixedShimura3.C
