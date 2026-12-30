import ZilberPink.Siegel.HeightBound.GenericPoint.Geometry
import ZilberPink.SiegelEffective.EffectiveHeightGeometry.Part01
import ZilberPink.SiegelEffective.EffectiveHeightGeometry.Endomorphisms
import ZilberPink.SiegelEffective.EffectiveHeightGeometry.Part03
set_option autoImplicit false
namespace SiegelZilberPink.SiegelHeightBound

theorem geo_open_n (l1 : L1) (l2 : L2) (l3 : L3) (l4 : L4) (l5 : L5) (l9 : L9) (l10 : TightHullExists) (l11 : SpecialDomainsAdmissible) (l12 : LieTransportOfStructure)
    (idl : EffectiveIdealBound) (u1 : AxSchanuelOnArc.U1) (j1 : AxSchanuelOnArc.J1) (j2 : AxSchanuelOnArc.J2) (j3 : AxSchanuelOnArc.J3) (had : AxSchanuelOnArc.HAd) (c2o : AxSchanuelOnArc.C2o) (c2b : AxSchanuelOnArc.C2b)
    (c2d : AxSchanuelOnArc.C2d) (c2e : AxSchanuelOnArc.C2e) (k4 : AxSchanuelOnArc.K4) (mon : AxSchanuelOnArc.MonodromyAlgebraOfCovering) (a1c : AxSchanuelOnArc.A1c) : GEOn :=
  have h2 := ha2 j1 j2 j3 ha1
  have e1 := eq1 l1 l2
  have en := eq1_n l1 l2
  have c := ch j2 j3 chainOperations_holds h2 e1
  have d2 := SiegelGenusDoubling.DB2_of_holds l1 j2 j3 SiegelGenusDoubling.DB1_holds
  have f := SiegelGenusDoubling.familyOfParts_holds j2 SiegelGenusDoubling.DB1_holds d2 (SiegelGenusDoubling.tensorSquareKey_implication_holds had (SiegelGenusDoubling.hodgeRepTensorSquareOfParts_holds u1 j3) k4)
    (SiegelGenusDoubling.spl_of_parts_holds j3 mon a1c l5)
  have mo := moveOfParts_holds hl_holds₂ push_holds
  have tp := effectiveTopologicalBound_of_parts j2 j3 c2b chainOperations_holds
    (zl_of_parts_holds j3 c2d (ZLa_holds c2o hankelDiscriminant_holds root_holds₂ mo) ZLb_holds (ZLc_holds hl_holds₂ hankelDiscriminant_holds))
    (shortGenerators_n j2 c2d mo (effectiveSeparatedPointsBound_of_segmentChainBound segmentChainBound_holds) (assembled_statement_holds chainOperations_holds) (SH1_holds j2 j3 liftUniqueness_holds (liftExistenceOfParts_holds c2e))) e1 c
    (mon1 j2 j3 e1 (ha3 h2 e1) uni (per h2 e1)) (br j2 j3 c2e liftUniqueness_holds) (near j2 j3 h2 e1) independentPoints_holds
    (heightGeometryBound_n hankelDiscriminant_holds HodgeTensorEquation.sep MarkingGaloisAction.res_holds nonvanishingNearHyperplane_holds) d2 f
  have s := effectiveSpanBound_of G.adjointTensorIdentities_holds
  have t2 := G.tensorPosDefFormOfParts_holds l1 G.adjointTensorIdentities_holds
  have t3 := G.tensor_projector_bound_of_parts l1 l3 l4 l5 G.adjointTensorIdentities_holds t2
  have cg := G.effectiveTensorCongruenceBound_of cong t2 t3
  have fc := G.fcl l1 l2 G.adjointTensorIdentities_holds
  have gp' := gp_n (pos esc irr) gram_n
  have e := G.end_n l1 l2 l3 l4 l9 l10 l11 l12 idl
  have n := HodgeTensorEquation.effective_group_bound_of j2 l4 l11 en c t3 (prop h2 e1 c tc) (HodgeTensorEquation.equivariantHeightBound_n l1 en G.adjointTensorIdentities_holds HodgeTensorEquation.ops_n)
    (effectiveGroupBoundFirst_of l5 l11 h2 e1 (G.effectiveTensorProjectorBound_of l1 l3 l4 l5 G.adjointTensorIdentities_holds t2)) (HodgeTensorEquation.effectiveGroupBoundSecond_of l1 l2 gram_n G.adjointTensorIdentities_holds s fc)
  have m := changeOfFrameOfParts_holds j2 j3 l2 l12 chainOperations_holds e1 c G.adjointTensorIdentities_holds
  geo_n j2 d2 tp (G.effectiveGroupBoundThird_of l2 l11 en G.adjointTensorIdentities_holds s t3 gp' fc (G.r1_n l1 G.adjointTensorIdentities_holds s t3 cg fc) e n m)
    (G.effectiveGroupBoundFourth_of l2 l11 en G.adjointTensorIdentities_holds s t3 gp' (G.r2_n l1 G.adjointTensorIdentities_holds s t3 cg) e n m)
end SiegelZilberPink.SiegelHeightBound
