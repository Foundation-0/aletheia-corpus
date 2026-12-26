/- Reading edition
Combines boundary support propagation, recursive prefix compatibility and an auxiliary
stage hypothesis to establish the auxiliary center condition throughout coefficient cover
resolution at multiplicity one.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.C.CenterConditionsUnderSchemeIsomorphisms
import R.AdditionalResults.O.OpenRestrictionOfCenterCertificates
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.B.BoundaryAndResidualOrderResolution
import R.AdditionalResults.M.MarkedBlowupStageTransportAndAppend
import R.AdditionalResults.M.MarkedStageCenterCertificates
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

def StageAuxiliaryCenterOne {k : Type u} [Field k] (D : MarkedBlowupStage.{u} k) : Prop :=
  AuxiliaryCenterCondition D.scheme3 D.structureMap2 D.ideal 1 D.boundarySupport2 D.center

theorem stage_auxiliary_center_one_iso_invariant (k : Type u) [Field k] :
    IsIsoInvariant (fun D : MarkedBlowupStage.{u} k => StageAuxiliaryCenterOne D) := by
  intro D A e hD
  show AuxiliaryCenterCondition (D.transport e).scheme3 (D.transport e).structureMap2 (D.transport e).ideal 1
      (D.transport e).boundarySupport2 (D.transport e).center
  rw [MarkedBlowupStage.transport_structure_map, MarkedBlowupStage.transport_ideal, MarkedBlowupStage.transport_center,
    MarkedBlowupStage.boundary_support_transport_iso]
  exact AuxiliaryCenterCondition.comap_iso3 e hD

namespace BoundarySeparation

def AuxiliaryStagesAfterBoundary (hinv : IsoTransportAxioms.{u}) (A : ℕ → ResolutionAlgorithm.{u}) (P : ℕ → Prop)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T) : Prop :=
  ∀ hft : AlgebraicGeometry.LocallyOfFiniteType
      ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2),
    ∀ hMarkedAdmissible : (BlowupSequenceData.ofBlowupSequence (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).toBlowupSequence2).MarkedAdmissible
        ((fullBoundaryResolution T h.valid hinv A).proj (fullBoundaryResolution T h.valid hinv A).length ≫
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
        ((fullBoundaryResolution T h.valid hinv A).ideal (fullBoundaryResolution T h.valid hinv A).length)
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).mult
        ((fullBoundaryResolution T h.valid hinv A).boundary (fullBoundaryResolution T h.valid hinv A).length),
      ∀ i < (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)).length,
        StageAuxiliaryCenterOne
          ((auxiliaryAsMarkedSequence (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid)
              (fullBoundaryResolution T h.valid hinv A) hft
              [CoordinateCoverResolution.finalTransform (fullBoundaryResolution T h.valid hinv A)
                (CoordinateCoverResolutionEquations.coefficientCoverCoordinateIdeal T h.valid)]
              (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length
              (A 0 (auxiliaryAfterBoundary T h.valid hinv A hft)) hMarkedAdmissible).stage5 i)

private theorem mem_boundary_zero_of_comap {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupSequenceData p I m E) (D : (u.obj 0).IdealSheafData) (C : X.IdealSheafData)
    (hC : C ∈ E) (hD : D = C.comap u.toBlowupSequenceData.isoZero.hom) :
    D ∈ u.boundary 0 := by
  subst hD
  rw [u.boundary_zero]
  exact List.mem_map.2 ⟨C, hC, rfl⟩

private theorem mem_boundary_support_succ {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupSequenceData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    {t : ℕ} (ht : t < u.length) (x : ↥(u.obj (t + 1)))
    (hx : ∃ J ∈ u.boundary t, (u.map t) x ∈ (J.support : Set ↥(u.obj t))) :
    ∃ J ∈ u.boundary (t + 1), x ∈ (J.support : Set ↥(u.obj (t + 1))) := by
  obtain ⟨J, hIndexJ, hJx⟩ := hx
  have h1 : x ∈ ⇑(u.map t) ⁻¹' (⋃ C ∈ u.boundary t, (C.support : Set ↥(u.obj t))) := by
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    exact ⟨J, hIndexJ, hJx⟩
  have h2 := u.preimage_boundary_support_subset hN ht h1
  simp only [Set.mem_iUnion, exists_prop] at h2
  exact h2

private theorem support_subset_boundary_of_descent {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupSequenceData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (hStep17 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t))) :
    ∀ t, t ≤ u.length → ∀ x : ↥(u.obj t), x ∈ ((D t).support : Set ↥(u.obj t)) →
      ∃ J ∈ u.boundary t, x ∈ (J.support : Set ↥(u.obj t)) := by
  intro t
  induction t with
  | zero =>
      intro _ x hx
      exact ⟨D 0, hD0, hx⟩
  | succ n ih =>
      intro hn x hx
      have hn' : n < u.length := hn
      exact mem_boundary_support_succ u hN hn' x (ih (le_of_lt hn') _ (hStep17 n hn' x hx))

private theorem stage_aux_of_centers_in_support {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (u : MarkedBlowupSequenceData p I m E)
    (hN : ∀ i ≤ u.length, AlgebraicGeometry.IsLocallyNoetherian (u.obj i))
    (D : ∀ t : ℕ, (u.obj t).IdealSheafData)
    (hD0 : D 0 ∈ u.boundary 0)
    (hStep17 : ∀ t, t < u.length → ∀ x : ↥(u.obj (t + 1)),
      x ∈ ((D (t + 1)).support : Set ↥(u.obj (t + 1))) →
        (u.map t) x ∈ ((D t).support : Set ↥(u.obj t)))
    (hCenterEq4 : ∀ t, t < u.length →
      ((u.center t).support : Set ↥(u.obj t)) ⊆ ((D t).support : Set ↥(u.obj t))) :
    ∀ i < u.length, StageAuxiliaryCenterOne (u.stage5 i) := by
  intro i hi
  refine AuxiliaryCenterCondition.basic2 ?_
  intro x hx
  have hx' : x ∈ ((u.center i).support : Set ↥(u.obj i)) := hx
  obtain ⟨J, hIndexJ, hJx⟩ := support_subset_boundary_of_descent u hN D hD0 hStep17 i (le_of_lt hi) x (hCenterEq4 i hi hx')
  exact (MarkedBlowupStage.mem_boundary_support_iff2 (u.stage5 i) x).2 ⟨J, hIndexJ, hJx⟩

private theorem stage_aux_append_recursive_resolution (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (j : ℕ) (hspec : BoundaryPrefixCompatibility P j (A j) B)
    (T S : ResolutionProblem.{u}) (hV : S.Valid3) (hdim : S.dim ≤ T.dim) (hBase73 : P T.dim)
    (hO : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (s : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (hj : j < S.boundary.length)
    (hs : ∀ i < s.length, StageAuxiliaryCenterOne (s.stage5 i)) :
    ∀ i < (CoordinateCoverResolution.appendRecursiveResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T) S s [] 0 j).length,
      StageAuxiliaryCenterOne
        ((CoordinateCoverResolution.appendRecursiveResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T) S s [] 0
          j).stage5 i) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.structureMap2) :=
    locally_of_finite_type_proj_comp hCoverCenter S hV s s.length le_rfl
  have hBoundarySnc : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2) (s.boundary s.length) := by
    have h0 := (hCoverCenter.stageGeometry S hV s.toPrincipalization2 s.length le_rfl).hChart8
    rw [ResolutionProblem.stageProblem_structureMap, ResolutionProblem.stageProblem_boundary,
      MarkedBlowupSequenceData.toPrincipalization_stageStructureMap, MarkedBlowupSequenceData.toPrincipalization_boundary] at h0
    exact h0
  have hDropBoundarySnc : IsSimpleNormalCrossings (s.proj s.length ≫ S.structureMap2)
      ([] ++ (s.boundary s.length).drop 0) := by
    rw [List.nil_append, List.drop_zero]
    exact hBoundarySnc
  have hVc : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).Valid3 :=
    auxiliary_problem_standard hCoverCenter S hV s hft [] 0 hDropBoundarySnc
  have hAuxDimLe : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim ≤ T.dim :=
    hCoverCenter.auxiliary_problem_dim_le hV s hft [] 0 hdim
  have hPAuxDim : P (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).dim := hmono _ _ hAuxDimLe hBase73
  have hbl : (s.boundary s.length).length = S.boundary.length + s.length :=
    MarkedBlowupSequenceData.boundary_length s s.length le_rfl
  have hjLtDropLen : j < ([] ++ (s.boundary s.length).drop 0).length := by
    simp only [List.nil_append, List.drop_zero, hbl]
    omega
  have hsep : ∀ C ∈ (s.boundary s.length).take 0,
      orderLocus (s.ideal s.length) S.mult ∩ (C.support : Set ↥(s.obj s.length)) = ∅ := by
    intro C hC
    simp at hC
  have hAuxOrderBound := CoordinateCoverRecursion.auxiliary_problem_order_bounded hCoverCenter S hV hV.one_le_mult hO s hft [] 0 hVc
  have hAuxSpec := CoordinateCoverRecursion.auxiliary_problem_differential_power hCoverCenter S hV hV.one_le_mult hO s hft [] 0 hVc
  have hjLtAuxLen : j < (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.length := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    exact hjLtDropLen
  obtain ⟨idealSeq, bv, -, hD0, hCenterEq4, hbt, hDef5, -, -⟩ :=
    hspec.shape (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0) hVc hPAuxDim hAuxOrderBound hAuxSpec hjLtAuxLen
  obtain ⟨hMarkedAdmissible, heq, -⟩ :=
    CoordinateCoverRecursion.append_recursive_of_compatible hCoverCenter hinv T P A B j hspec
      (CoordinateCoverStage.indexedRecursiveResolutions A T) (fun _ _ _ => rfl) S hV hV.one_le_mult hO s [] 0 hft
      hAuxDimLe hPAuxDim hVc hjLtDropLen hsep
  rw [heq]
  intro i hi
  refine MarkedBlowupSequenceData.append_preserves_stage_property s _ hinv (fun stageIdx => StageAuxiliaryCenterOne stageIdx)
    (stage_auxiliary_center_one_iso_invariant S.base) hs ?_ i hi
  have hAuxBoundaryEq : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary = s.boundary s.length := by
    rw [CoordinateCoverResolutionEquations.auxiliary_problem_boundary]
    simp
  have hAuxBoundaryMem : (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.get ⟨j, hjLtAuxLen⟩ ∈
      s.boundary s.length := by
    rw [← hAuxBoundaryEq]
    exact List.getElem_mem hjLtAuxLen
  refine stage_aux_of_centers_in_support _ ?_ idealSeq ?_ ?_ ?_
  · intro n hn
    exact auxiliary_stage_locally_noetherian hCoverCenter S hV s hft [] 0 hVc
      (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)) n hn
  · exact mem_boundary_zero_of_comap
      ((BlowupSequenceData.ofBlowupSequence (A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).toBlowupSequence2).toMarked
        (s.proj s.length ≫ S.structureMap2) (s.ideal s.length) S.mult (s.boundary s.length) hMarkedAdmissible)
      (idealSeq 0) ((CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0).boundary.get ⟨j, hjLtAuxLen⟩) hAuxBoundaryMem hD0
  · intro n hn x hx
    by_cases hCase16 : bv = true ∧ n = 0
    · have hSeqStep : idealSeq (n + 1) = (idealSeq n).comap
          ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).stepMap2 n) := by
        obtain ⟨idx, rfl⟩ := hCase16
        exact (hbt idx).2.2
      rw [hSeqStep] at hx
      have hx2 : x ∈ ((idealSeq n).comap
          ((A j (CoordinateCoverResolutionEquations.auxiliaryProblem S s hft [] 0)).stepMap2 n)).support := hx
      exact (mem_comap_support_iff _ _ x).1 hx2
    · rw [hDef5 n hn hCase16] at hx
      exact strict_transform_support_subset _ _ _ hx
  · exact hCenterEq4

theorem coefficient_cover_aux_center_of_one (hCoverCenter : CoverCenterHypotheses.{u}) (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (hmono : ∀ a b : ℕ, a ≤ b → P b → P a) (A : ℕ → ResolutionAlgorithm.{u})
    (B : ResolutionAlgorithm.{u}) (hspec : ∀ j : ℕ, BoundaryPrefixCompatibility P j (A j) B)
    (T : ResolutionProblem.{u}) (h : CoordinateCoverStage.StageHypotheses2 P T)
    (hStageHyp2 : AuxiliaryStagesAfterBoundary hinv A P T h) (hMultOne3 : T.mult = 1) (t : ℕ)
    (ht : t <
      (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv (CoordinateCoverStage.indexedRecursiveResolutions A T)).length) :
    AuxiliaryCenterCondition
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.obj2 t)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
          (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.structureMap2 t ≫
        (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).structureMap2)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.ideal t) 1
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.boundarySupport t)
      ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).toPrincipalization2.center t) := by
  have hV : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).Valid3 := coefficient_cover_problem_standard hCoverCenter P T h
  have hO := coefficient_cover_order_bound2 hCoverCenter P T h
  have hCoeffDimLe : (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).dim ≤ T.dim :=
    hCoverCenter.coefficient_cover_dim_le T h.valid
  have main : ∀ j : ℕ, j ≤ (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length →
      ∀ i < (CoordinateCoverResolution.iterateBoundaryResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) j).length,
        StageAuxiliaryCenterOne ((CoordinateCoverResolution.iterateBoundaryResolution hinv T (CoordinateCoverStage.indexedRecursiveResolutions A T)
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) j).stage5 i) := by
    intro j
    induction j with
    | zero =>
        intro _ i hi
        rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_zero] at hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
        intro hn
        have hnlt : n < (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).boundary.length := hn
        rw [CoordinateCoverResolutionEquations.iterate_boundary_resolution_succ]
        exact stage_aux_append_recursive_resolution hCoverCenter hinv P hmono A B n (hspec n) T
          (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid) hV hCoeffDimLe h.dimProp hO _ hnlt
          (ih (le_of_lt hnlt))
  obtain ⟨hft, -, -, hMarkedAdmissible, heq, -⟩ := auxiliary_problem_properties hCoverCenter hinv P hmono A B hspec T h
  have key : ∀ i < (CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
      (CoordinateCoverStage.indexedRecursiveResolutions A T)).length,
      StageAuxiliaryCenterOne ((CoordinateCoverResolutionEquations.resolveCoefficientCover T h.valid hinv
        (CoordinateCoverStage.indexedRecursiveResolutions A T)).stage5 i) := by
    rw [heq]
    intro i hi
    exact MarkedBlowupSequenceData.append_preserves_stage_property _ _ hinv (fun stageIdx => StageAuxiliaryCenterOne stageIdx)
      (stage_auxiliary_center_one_iso_invariant (CoordinateCoverResolutionEquations.coefficientCoverProblem T h.valid).base)
      (main _ le_rfl) (hStageHyp2 hft hMarkedAdmissible) i hi
  have hk := key t ht
  unfold StageAuxiliaryCenterOne at hk
  rw [MarkedBlowupSequenceData.stage_boundary_support_eq] at hk
  rw [MarkedBlowupSequenceData.toPrincipalization_proj]
  exact hk

end BoundarySeparation

end SchemeGeometry

end
