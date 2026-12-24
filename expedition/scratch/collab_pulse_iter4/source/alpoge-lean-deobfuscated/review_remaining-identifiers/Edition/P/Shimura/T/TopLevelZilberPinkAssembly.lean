/- Reading edition
Combines the packaged hypothesis bundles into an intermediate core statement and then
derives the final conclusion from it, chaining previously established structural and
analytic inputs.
-/

import P.Shimura.A.AdmissibleSetupExistence
import P.Shimura.R.RepresentationBlockDecomposition
import P.Shimura.S.SiegelLiftsAndHermitianDomainPoints
import P.Shimura.F.FrameCoordinatesAndModerateGrowth
import P.Shimura.P.PeriodDomainChartAssembly
import P.Shimura.Z.ZilberPinkTransferAssembly
import P.Shimura.I.IntegralLiftsOfSymplecticAutomorphisms
import P.Shimura.S.SymbolStatementProofs
import P.Shimura.I.ImaginaryDeterminantTransformationRules
import P.Shimura.M.ModularFormCoordinateTraces
import P.Shimura.P.ParametrizationEquivarianceLemmas
import P.Shimura.J.JointDomainModelAssembly
import P.MixedShimura.C.ClosedSetTransportUnderSymmetries
import P.MixedShimura.J.JacobiDescentAndMixedTransfer

set_option autoImplicit false
namespace MixedShimura3.FinalAssembly

theorem core_of_hypotheses (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) : HasArithmeticDomainModel :=
  have pt := FinalAssembly.periodPoints2 a
  have b := fiberPoint a.l.hML2
  have t := transfer_of_domain_lifts a b pt
  have f := analytic_frame_coordinates b a.l.hML2 a.l.hMFourth pt depth4.trivialCase
  exists_domain_model_of_inputs a (LieAlgebraModels.chartData2 a y) b pt (RelationInput.admissible_of_index a pt t) f
    (pre_finiteness_statement_holds ⟨a.G.f.hLTwo, a.G.f.hSecondAux2, a.l.hML2, a.l.hOptimalInput, a.l.hSymmetricInput, a.l.hMFourth⟩ a.l.hMatrixInput a.G.f.hThetaExtension a.b.hB1 a.b.hMLeB2 a.a.hAssembled b t f)
    (GateVarIndex.finiteness_statement_holds a b pt t f depth4.bound_of_combined_polynomial_families S.isAut_unipotent_real) (Eq.frameEquations a b pt) (productCoeff.automorphic_separation_main x.cone S.ChartAmalgamation.convex_frame_parametrization S.isAut_unipotent_real)
theorem final_of_core (a : OptimalSubvarietyInputs) (d : HasArithmeticDomainModel) : zilberPinkConsequences := final_of_joint_models
  (MixedShimura2.ProjectiveTransfer.pure_case_transfer_of_inputs a.G.f a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth a.l.hMatrixInput a.l.subvar a.l.faithfulEmb a.k.projTransport a.b.hB1 a.b.frobBase a.b.hMLeB2 a.b.hDefMatrix
    a.b.stabilizer2 a.b.hBoundInput3 a.b.frobStep a.a.hAssembled)
  (MixedShimura2.ProjectiveTransfer.mixed_transfer_via_descent a.G.f a.l.hML2 a.l.hOptimalInput a.l.hSymmetricInput a.l.hMFourth a.l.hMatrixInput a.l.subvar a.l.subvarSpec a.l.dataExists a.l.algebraic a.k.projTransport a.b.hB1 a.b.frobBase
    a.b.hMLeB2 a.b.stabilizer2 a.b.hBoundInput3 a.b.frobStep a.a.hAssembled) d
theorem final_theorem (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) : zilberPinkConsequences := final_of_core a (core_of_hypotheses a x y)

end MixedShimura3.FinalAssembly
