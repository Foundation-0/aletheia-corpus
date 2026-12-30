import ZilberPink.Siegel.HeightBound.GenericPoint.Irreducibility
import ZilberPink.Siegel.HeightBound.GenericPoint.Positivity
import ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part02
import ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part03
import ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part05
import ZilberPink.Siegel.HeightBound.GenericPoint.Steps.Part06
import ZilberPink.Siegel.HeightBound.GenericPoint.Gram
import ZilberPink.Siegel.HeightBound.GenericPoint.Unipotent
import ZilberPink.Siegel.GaloisAction.Part04
import ZilberPink.Siegel.HeightBound.GenericPoint.Periods
import ZilberPink.Siegel.HeightBound.GenericPoint.GridBound
import ZilberPink.Siegel.HeightBound.HodgeTensors.RootSeparation
import ZilberPink.Siegel.GenusDoubling.FamilyOfPairs
import ZilberPink.Siegel.HeightBound.Endomorphisms.Action
import ZilberPink.Siegel.HeightBound.Endomorphisms.EndomorphismAlgebra
import ZilberPink.Siegel.HeightBound.HodgeTensors.AdmissibleAlgebra
import ZilberPink.Siegel.HeightBound.HodgeTensors.HodgeAlongShortWords
import ZilberPink.Siegel.HeightBound.HodgeTensors.PositiveWeightPart
import ZilberPink.Siegel.HeightBound.PolynomialNonvanishing.GridNonvanishing
import ZilberPink.Siegel.HeightBound.PolynomialNonvanishing.IndependentPoints
import ZilberPink.Siegel.HeightBound.Generation.Congruence
import ZilberPink.Siegel.HeightBound.Generation.Geometry
import ZilberPink.Siegel.HeightBound.Generation.Part01
import ZilberPink.Siegel.HeightBound.Generation.Part02
import ZilberPink.Siegel.HeightBound.Generation.Span
import ZilberPink.Siegel.HeightBound.Generation.Part03
import ZilberPink.Siegel.ShortGeneratorsPunctures.Part01
import ZilberPink.Siegel.ShortGeneratorsPunctures.Part02
import ZilberPink.Siegel.ShortGeneratorsPunctures.HankelDiscriminant
import ZilberPink.Siegel.ShortGeneratorsPunctures.Part04
import ZilberPink.Siegel.ShortGeneratorsPunctures.Part05
set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)

theorem geo_open (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l5 : L5) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure)
    (idl : IdealDenominatorBound) (u1 : AxSchanuelOnArc.U1) (j1 : AxSchanuelOnArc.J1) (j2 : AxSchanuelOnArc.J2) (j3 : AxSchanuelOnArc.J3) (had : AxSchanuelOnArc.HAd) (c2o : AxSchanuelOnArc.C2o) (c2b : AxSchanuelOnArc.C2b)
    (c2d : AxSchanuelOnArc.C2d) (c2e : AxSchanuelOnArc.C2e) (k4 : AxSchanuelOnArc.K4) (mon : AxSchanuelOnArc.MonodromyAlgebraOfCovering) (a1c : AxSchanuelOnArc.A1c) : SmallIdealOrFewTranslates :=
  have h2 := ha2 j1 j2 j3 ha1
  have e1 := eq1 l1 l2
  have c := ch j2 j3 chainOperations_holds h2 e1
  have d2 := SiegelGenusDoubling.DB2_of_holds l1 j2 j3 SiegelGenusDoubling.DB1_holds
  have f := SiegelGenusDoubling.familyOfParts_holds j2 SiegelGenusDoubling.DB1_holds d2 (SiegelGenusDoubling.tensorSquareKey_implication_holds had (SiegelGenusDoubling.hodgeRepTensorSquareOfParts_holds u1 j3) k4)
    (SiegelGenusDoubling.spl_of_parts_holds j3 mon a1c l5)
  geometricBound_of_parts l1 l2 l3 l4 l5 l9 l10 l11 l12 idl j2 j3 d2
    (shortMonodromy_of_parts j1 j2 j3 c2o c2b c2d c2e d2 f chainOperations_holds h2 e1 c liftUniqueness_holds liftExistenceOfParts_holds hl_holds₂ push_holds moveOfParts_holds
      hankelDiscriminant_holds root_holds₂ ZLa_holds ZLb_holds ZLc_holds zl_of_parts_holds segmentChainBound_holds twoSegmentChainOfParts_holds assembled_statement_holds SH1_holds shortGenerators_holds
      ha3 uni per mon1 br near HodgeTensorEquation.sep MarkingGaloisAction.res_holds nonvanishingNearHyperplane_holds independentPoints_holds bp shortMonodromyOfParts_holds)
    chainOperations_holds h2 e1 c esc irr pos gram gp G.adjointTensorIdentities_holds spn cong G.tensorPosDefFormOfParts_holds G.tensor_projector_bound_of_parts G.tensorCommutatorBoundOfParts_holds G.fcl G.r1 G.r2 G.end_of tc prop HodgeTensorEquation.ops
    HodgeTensorEquation.holomorphicHodgeEquationOfParts_holds gn1 HodgeTensorEquation.orbitSpanProjectorOfParts_holds HodgeTensorEquation.admissibleAlgebraOfParts_holds changeOfFrameOfParts_holds G.oneBranchFirstTypeOfParts_holds G.oneBranchSecondTypeOfParts_holds geo
end SiegelZilberPink.SiegelHeightBound
