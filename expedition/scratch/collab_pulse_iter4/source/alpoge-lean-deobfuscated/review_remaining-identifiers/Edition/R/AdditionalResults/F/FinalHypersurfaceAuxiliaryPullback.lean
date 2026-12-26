/- Reading edition
Uses compatibility of final hypersurface transforms and the initial boundary prefix to
obtain and select pullback comparison data for auxiliary resolutions.
-/

import Mathlib
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedSequencePrefixesAndResolutionLoops
import R.AdditionalResults.A.AppendingReindexedSequencePullbacks
import R.AdditionalResults.R.ReindexedPullbackDataRoundTrip
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.R.ReindexedStrictTransformPullbacks
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.S.SurvivingBoundaryIndexPullback
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

namespace FinalTransformPullback

variable (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u}) (limitAlg2 : ResolutionAlgorithm.{u})
  (S : ResolutionProblem.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q]
  (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
  (s' : MarkedBlowupSequenceData (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal
      (BoundaryPullbackComparison.reducedPullbackProblem S q).mult (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary)
  (Datum2 : ReindexedPullbackData q s'.toPrincipalization2.toBlowupSequence2 s.toPrincipalization2.toBlowupSequence2)
  (hLftS : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2))
  (hLftReduced : AlgebraicGeometry.LocallyOfFiniteType
    (s'.proj s'.length ≫ (BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2))

theorem final_transform_comap
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (H : S.scheme.IdealSheafData) :
    CoordinateCoverResolution.finalTransform s' (H.comap q)
      = (CoordinateCoverResolution.finalTransform s H).comap Datum2.finalMap := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have h1 : CoordinateCoverResolution.finalTransform s' (H.comap q) = s'.strictTransformAt s'.length (H.comap q) := by
    rw [CoordinateCoverResolution.finalTransform_eq_transformAt, BoundarySeparation.transform_at_eq_strict_transform]
  have h2 : CoordinateCoverResolution.finalTransform s H = s.strictTransformAt s.length H := by
    rw [CoordinateCoverResolution.finalTransform_eq_transformAt, BoundarySeparation.transform_at_eq_strict_transform]
  rw [h1, h2]
  exact (BoundaryPullbackComparison.final_strict_transform_comap S q s s' Datum2 hCoverCenter hV hV' H).symm

include Datum2 in
theorem exists_auxiliary_pullback_comparison
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hspec : BoundaryPrefixCompatibility P 0 (A 0) limitAlg2)
    (H : S.scheme.IdealSheafData)
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hOrderLe : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).dim ≤ T.dim)
    (hPAux : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).dim)
    (hVU : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).Valid3)
    (hAuxReduced : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim ≤ T.dim)
    (hPAuxReduced : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim)
    (hVU' : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).Valid3)
    (hsep : BoundarySeparation.OrderLocusAvoidsBoundary S s S.boundary.length)
    (hReducedProp : BoundarySeparation.OrderLocusAvoidsBoundary (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) :
    isPullbackAfterOmittingEmptyCenters q
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length 0).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) S s
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length 0).toPrincipalization2.toBlowupSequence2 := by
  have : AlgebraicGeometry.Flat q := inferInstance
  have hSmoothMap3 : AlgebraicGeometry.Smooth Datum2.finalMap := ReindexedPullbackData.smooth_final_map Datum2
  have hSmooth : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.structureMap2) :=
    BoundarySeparation.smooth_proj_comp hCoverCenter S hV s s.length le_rfl
  have hFinalComap : CoordinateCoverResolution.finalTransform s' (H.comap q)
      = (CoordinateCoverResolution.finalTransform s H).comap Datum2.finalMap :=
    final_transform_comap S q s s' Datum2 hCoverCenter hV hV' H
  have hlist : List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Datum2.finalMap)
      [CoordinateCoverResolution.finalTransform s H] = [CoordinateCoverResolution.finalTransform s' (H.comap q)] :=
    congrArg (fun Z => [Z]) hFinalComap.symm
  have hResolutionEq : ResolutionProblem.BoundaryEquiv
      (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Datum2.finalMap)
        (List.drop S.boundary.length (s.boundary s.length)))
      (List.drop (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length (s'.boundary s'.length)) :=
    BoundaryPullbackComparison.boundary_equiv_symm
      (BoundaryPullbackComparison.final_exceptional_tail_equiv S q s s' Datum2 hCoverCenter hV hV')
  have e1 : ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
        S.boundary.length).pullbackAlong (s'.obj s'.length)
      (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
        S.boundary.length).structureMap2) Datum2.finalMap).boundary
      = List.map (fun D => D.comap Datum2.finalMap)
        (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length).boundary :=
    ResolutionProblem.pullback_along_boundary _ _ _ _
  have e2 := CoordinateCoverResolutionEquations.auxiliary_problem_boundary S s hLftS
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length
  have hEquations := CoordinateCoverResolutionEquations.auxiliary_problem_boundary (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
    [CoordinateCoverResolution.finalTransform s' (H.comap q)] (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length
  have hbe : ResolutionProblem.BoundaryEquiv
      ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length).pullbackAlong (s'.obj s'.length)
        (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length).structureMap2) Datum2.finalMap).boundary
      (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary := by
    rw [e1, e2, hEquations, hFinalComap]
    exact BoundaryPullbackComparison.boundary_equiv_cons hResolutionEq
  have hTakeEq : List.take (0 + 1)
        (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary
      = List.take (0 + 1)
        ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
            S.boundary.length).pullbackAlong (s'.obj s'.length)
          (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
            S.boundary.length).structureMap2) Datum2.finalMap).boundary := by
    have t : [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        = [(CoordinateCoverResolution.finalTransform s H).comap Datum2.finalMap] := congrArg (fun Z => [Z]) hFinalComap
    rw [e1, e2, hEquations]
    exact t
  have hLenPos : 0 < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
      S.boundary.length).boundary.length := by
    rw [e2]
    simp
  have hBoundaryPos2 : 0 < (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
      [CoordinateCoverResolution.finalTransform s' (H.comap q)]
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary.length := by
    rw [hEquations]
    simp
  have hRecStep := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hm hO s hLftS
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length hVU
  have hRecSpec := CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hm hO s hLftS
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length hVU
  have hRecFirstPb := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderLe s'
    hLftReduced [CoordinateCoverResolution.finalTransform s' (H.comap q)]
    (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length hVU'
  have hpb := BoundaryPullbackComparison.auxiliary_problem_pullback_eq S q s s' Datum2 hCoverCenter hV hV' hLftS hLftReduced hSmooth
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length
    (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length
  have hAppendEq : List.append
        (List.map (fun Z : (s.obj s.length).IdealSheafData => Z.comap Datum2.finalMap)
          [CoordinateCoverResolution.finalTransform s H])
        (List.drop (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length (s'.boundary s'.length))
      = (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary :=
    (congrArg (fun L => List.append L
      (List.drop (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length (s'.boundary s'.length)))
      hlist).trans hEquations.symm
  have hBoundaryLength2 :
      ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length).pullbackAlong (s'.obj s'.length)
        (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length).structureMap2) Datum2.finalMap).withBoundary
        (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary
      = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length :=
    ((congrArg (fun L =>
        ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
            S.boundary.length).pullbackAlong (s'.obj s'.length)
          (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
            S.boundary.length).structureMap2) Datum2.finalMap).withBoundary L) hAppendEq).symm.trans hpb).trans
      (congrArg (fun E => CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced E
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) hlist)
  have hUnique4 : ∀ W : ResolutionProblem.{u},
      W = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length → W.Valid3 := by
    intro W hW
    subst hW
    exact hVU'
  have hUnique5 : ∀ W : ResolutionProblem.{u},
      W = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length → P W.dim := by
    intro W hW
    subst hW
    exact hPAuxReduced
  have hUnique3 : ∀ W : ResolutionProblem.{u},
      W = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length → W.OrderBoundedByMult := by
    intro W hW
    subst hW
    exact hRecFirstPb
  have hUnique : ∀ W : ResolutionProblem.{u},
      W = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length → 0 < W.boundary.length := by
    intro W hW
    subst hW
    exact hBoundaryPos2
  have hUnique2 : ∀ W : ResolutionProblem.{u},
      W = CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length →
      ∀ hft : AlgebraicGeometry.LocallyOfFiniteType W.structureMap2, W.DifferentialPowerCondition hft := by
    intro W hW hft
    subst hW
    exact CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderLe s' hLftReduced
      [CoordinateCoverResolution.finalTransform s' (H.comap q)]
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length hVU'
  have hInitialSpec3 := @BoundaryPrefixCompatibility.smoothPullback P 0 (A 0) limitAlg2 hspec
    (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H] S.boundary.length)
    hVU hPAux hRecStep hRecSpec hLenPos (s'.obj s'.length)
    (Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
      S.boundary.length).structureMap2) Datum2.finalMap (ReindexedPullbackData.smooth_final_map Datum2) rfl
    (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
      [CoordinateCoverResolution.finalTransform s' (H.comap q)]
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).boundary
    hbe hTakeEq (hUnique4 _ hBoundaryLength2) (hUnique5 _ hBoundaryLength2) (hUnique3 _ hBoundaryLength2) (hUnique2 _ hBoundaryLength2 _)
    (hUnique _ hBoundaryLength2)
  have hp : Datum2.finalMap ≫ (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).structureMap2
      = (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).structureMap2 :=
    (congrArg (fun mm => Datum2.finalMap ≫ mm)
        (CoordinateCoverResolutionEquations.auxiliary_problem_structure_map S s hLftS
          [CoordinateCoverResolution.finalTransform s H] S.boundary.length)).trans
      ((BoundaryPullbackComparison.final_map_comp_proj_structure_map S q s s' Datum2).trans
        (CoordinateCoverResolutionEquations.auxiliary_problem_structure_map (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).symm)
  have hI : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
        S.boundary.length).ideal.comap Datum2.finalMap
      = (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).ideal :=
    (congrArg (fun J => J.comap Datum2.finalMap)
        (CoordinateCoverRecursion.auxiliary_problem_ideal S s hLftS
          [CoordinateCoverResolution.finalTransform s H] S.boundary.length)).trans
      ((BoundaryPullbackComparison.final_coefficient_ideal_comap S q s s' Datum2 hCoverCenter hV hV' hLftS hLftReduced hSmooth).trans
        (CoordinateCoverRecursion.auxiliary_problem_ideal (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).symm)
  have hAuxEq : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
        S.boundary.length).mult
      = (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).mult :=
    (CoordinateCoverResolutionEquations.auxiliary_problem_mult S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).trans
      (CoordinateCoverResolutionEquations.auxiliary_problem_mult (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).symm
  have inner : isPullbackAfterOmittingEmptyCenters Datum2.finalMap
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
          [CoordinateCoverResolution.finalTransform s' (H.comap q)]
          (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length)).toBlowupSequence2
      (A 0 (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS [CoordinateCoverResolution.finalTransform s H]
          S.boundary.length)).toBlowupSequence2 :=
    seqPullback_congr_problem (A 0) _ _ _ _ Datum2.finalMap _ _ _ _ _ _ _ _ hp hI hAuxEq rfl hInitialSpec3
  have hExtraLengthPos : 0 < ([CoordinateCoverResolution.finalTransform s H] ++
      (s.boundary s.length).drop S.boundary.length).length := by simp
  have hExtraPrimeLengthPos : 0 < ([CoordinateCoverResolution.finalTransform s' (H.comap q)] ++
      (s'.boundary s'.length).drop (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).length := by simp
  obtain ⟨auxProblem, heq, -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A limitAlg2 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) S hV hm hO s
    [CoordinateCoverResolution.finalTransform s H] S.boundary.length hLftS hDimLe hPAux hVU hExtraLengthPos
    (CoordinateResolutionPullback.order_locus_disjoint_boundary_prefix S s S.boundary.length hsep)
  obtain ⟨auxResult, heq', -⟩ := CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A limitAlg2 0 hspec
    (fun S₀ _ i => A i S₀) (fun _ _ _ => rfl) (BoundaryPullbackComparison.reducedPullbackProblem S q) hV' hm hOrderLe s'
    [CoordinateCoverResolution.finalTransform s' (H.comap q)] (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length
    hLftReduced hAuxReduced hPAuxReduced hVU' hExtraPrimeLengthPos
    (CoordinateResolutionPullback.order_locus_disjoint_boundary_prefix (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length hReducedProp)
  rw [heq, heq']
  exact append_principalization_pullback_fields q s _ s' _ hinv Datum2
    (inner.nonempty_reindexed_pullback_data.some.toData2)

include Datum2 in
def auxiliaryPullbackComparison
    (hinv : IsoTransportAxioms.{u}) (T : ResolutionProblem.{u})
    (hCoverCenter : CoverCenterHypotheses.{u})
    (hspec : BoundaryPrefixCompatibility P 0 (A 0) limitAlg2)
    (H : S.scheme.IdealSheafData)
    (hV : S.Valid3) (hV' : (BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3)
    (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hOrderLe : ∀ x : ↥(BoundaryPullbackComparison.reducedPullbackProblem S q).scheme,
      orderAt (BoundaryPullbackComparison.reducedPullbackProblem S q).ideal x ≤ ((S.mult : ℕ) : ℕ∞))
    (hDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).dim ≤ T.dim)
    (hPAux : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).dim)
    (hVU : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hLftS
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length).Valid3)
    (hAuxReduced : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim ≤ T.dim)
    (hPAuxReduced : P (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).dim)
    (hVU' : (CoordinateCoverResolutionEquations.auxiliaryProblem (BoundaryPullbackComparison.reducedPullbackProblem S q) s' hLftReduced
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length).Valid3)
    (hsep : BoundarySeparation.OrderLocusAvoidsBoundary S s S.boundary.length)
    (hReducedProp : BoundarySeparation.OrderLocusAvoidsBoundary (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
      (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length) :
    ReindexedPullbackData q
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) (BoundaryPullbackComparison.reducedPullbackProblem S q) s'
        [CoordinateCoverResolution.finalTransform s' (H.comap q)]
        (BoundaryPullbackComparison.reducedPullbackProblem S q).boundary.length 0).toPrincipalization2.toBlowupSequence2
      (CoordinateCoverResolution.appendRecursiveResolution hinv T (fun S₀ _ i => A i S₀) S s
        [CoordinateCoverResolution.finalTransform s H] S.boundary.length 0).toPrincipalization2.toBlowupSequence2 :=
  (isPullbackAfterOmittingEmptyCenters.nonempty_reindexed_pullback_data
    (exists_auxiliary_pullback_comparison (P := P) (A := A) (limitAlg2 := limitAlg2) (S := S) (q := q)
      (s := s) (s' := s') (Datum2 := Datum2) (hLftS := hLftS) (hLftReduced := hLftReduced)
      (hinv := hinv) (T := T) (hCoverCenter := hCoverCenter) (hspec := hspec) (H := H)
      (hV := hV) (hV' := hV') (hm := hm) (hO := hO) (hOrderLe := hOrderLe)
      (hDimLe := hDimLe) (hPAux := hPAux) (hVU := hVU)
      (hAuxReduced := hAuxReduced) (hPAuxReduced := hPAuxReduced) (hVU' := hVU')
      (hsep := hsep) (hReducedProp := hReducedProp))).some

end FinalTransformPullback

end SchemeGeometry

end
