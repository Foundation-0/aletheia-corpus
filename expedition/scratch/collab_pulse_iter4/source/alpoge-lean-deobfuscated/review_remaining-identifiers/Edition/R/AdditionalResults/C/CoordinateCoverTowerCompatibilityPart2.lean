/- Reading edition
Combines weighted derivative estimates, hypersurface comparison, boundary compatibility
and descent under smooth pullback and field extension to establish bounded order tower
compatibility for the combined resolution algorithm.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.T.TrivialBoundaryDivisorRemoval
import R.AdditionalResults.S.SmoothPullbackOfNormalCrossings
import R.AdditionalResults.S.SmoothCartierDivisorCoordinateCharts
import R.AdditionalResults.D.DerivativeIdealsUnderFieldExtension
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.S.StandardnessUnderFieldBaseChange
import R.AdditionalResults.R.RetainedCentersInSequencePullbacks
import R.AdditionalResults.T.TrimmingUnitCentersFunctoriality
import R.AdditionalResults.B.BlowupSequenceBaseChangeProperties
import R.AdditionalResults.S.StandardnessUnderSmoothPullback
import R.AdditionalResults.B.BlowupSequencePullbackLength
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.A.AffineEtaleCoversByOpenCoproducts
import R.AdditionalResults.V.VanishingIdealCenterAxioms
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.E.EtaleComparisonOfAdaptedHypersurfaces
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.W.WeightedDerivativeIdealFiltrationPart2
import R.AdditionalResults.W.WeightedCoefficientIdeals
import R.AdditionalResults.W.WeightedDerivativeIdealSequenceTheory
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.O.OpenRestrictionOfCenterCertificates
import R.AdditionalResults.I.InductiveCenterConditions
import R.AdditionalResults.K.KrullDimensionUnderEtaleSmoothMaps
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.D.DimensionInductiveAlgorithmBuilder
import R.AdditionalResults.C.ConditionalPrincipalizationAssembly
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.L.LocalBoundaryMonomialEquivalence
import R.AdditionalResults.C.CenterInvarianceUnderUnitBoundaryChanges
import R.AdditionalResults.A.AdaptedHypersurfaceFieldBaseChange
import R.AdditionalResults.A.AdaptedHypersurfaceSmoothPullback
import R.AdditionalResults.R.RecursiveCoefficientSequenceCompatibility
import R.AdditionalResults.R.RecursiveResolutionBaseChange
import R.AdditionalResults.A.AuxiliaryCenterOpenCoverDescent
import R.AdditionalResults.A.AdaptedHypersurfaceComparisonHypotheses
import R.AdditionalResults.R.ResolutionAuxiliaryFacts
import R.AdditionalResults.M.MarkedAdmissibilityDescentOnOpenCovers
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.B.BoundarySeparationInduction
import R.AdditionalResults.C.CoordinateCoverResolutionDescent
import R.AdditionalResults.C.CoefficientCoverBoundarySeparation
import R.AdditionalResults.C.CoordinateCoverResolutionStageHypotheses
import R.AdditionalResults.M.MultiplicityOneCoefficientCoverComparison
import R.AdditionalResults.C.CoordinateCoverTowerCompatibility
import R.AdditionalResults.C.CoordinateCoverResolutionEquations
import R.AdditionalResults.C.CoefficientCoverResolutionProperties
import R.AdditionalResults.C.CoordinateCoverFieldBaseChange
import R.AdditionalResults.C.CoordinateCoverResolutionDescentPart2
import R.AdditionalResults.C.CoordinateCoverSmoothPullbackDescent
import R.AdditionalResults.C.CoordinateCoverEmptyLocusPullback
import R.AdditionalResults.C.CoefficientCoverGeometryAndDimension
import R.AdditionalResults.C.CoefficientCoverSequenceDescent
import R.AdditionalResults.C.CoefficientCoverStageGeometry
import R.AdditionalResults.C.CoefficientCoverHypothesesAssembly
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.C.CoordinateResolutionSmoothPullback
import R.AdditionalResults.B.BoundarySeparationMultiplicityOne
import R.AdditionalResults.C.CoordinateResolutionPullbackComparison
import R.AdditionalResults.C.CoordinateIdealResolutionBaseChange
import R.AdditionalResults.B.BoundaryReindexingUnderBaseChange
import R.AdditionalResults.B.BlowupSequenceIsosAndBoundaryPrefixes
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSequencesFromControlledTransforms
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.R.ResolutionDimensionAndBoundaryEquivalence
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace SchemeGeometry.CoordinateCoverCompatibility

theorem weighted_derivative_theory_holds : WeightedDerivativeIdealTheory.{u} :=
  weighted_derivative_ideal_theory weighted_derivative_succ_le.{u} weighted_derivative_mul_le.{u}

theorem etale_hypersurface_comparison : EtaleAdaptedHypersurfaceComparison.{u} := by
  apply SchemeGeometry.exists_etale_comparison_of_adapted

theorem smoothPullbackPreservesStandard : AdaptedHypersurfaceComparison.SmoothPullbackPreservesStandard.{u} := by
  rw [AdaptedHypersurfaceComparison.smoothPullbackPreservesStandard_iff]
  intro T hV Y q h hSmooth31 hqc hq
  have : AlgebraicGeometry.Smooth h := hSmooth31
  have : AlgebraicGeometry.QuasiCompact q := hqc
  exact ResolutionProblem.pullback_isStandard_of_smooth T hV Y q h hq

theorem standard_field_base_change : CoordinateCoverFieldBaseChange.StandardFieldBaseChange.{u} := by
  unfold SchemeGeometry.CoordinateCoverFieldBaseChange.StandardFieldBaseChange
  intros
  apply ResolutionProblem.base_change_isStandard
  all_goals assumption

theorem order_at_field_base_change2 : CoordinateCoverFieldBaseChange.OrderAtFieldBaseChange.{u} := by
  intro T L _ _ f hV y
  have : CharZero T.base := f.charZero
  cases hV
  have : AlgebraicGeometry.Smooth T.structureMap2 := by assumption
  exact SchemeGeometry.order_at_field_base_change T.structureMap2 (CommRingCat.ofHom f) T.ideal y

private theorem iterated_deriv_ideal_base_change
    {k L : Type u} [Field k] [Field L]
    {X Y : Scheme.{u}} (structMap2 : X ⟶ Spec (CommRingCat.of k))
    (hDimY : Y ⟶ Spec (CommRingCat.of L))
    [AlgebraicGeometry.Smooth structMap2] [AlgebraicGeometry.Smooth hDimY]
    (f : k →+* L) (q : Y ⟶ X)
    (hq : IsPullback q hDimY structMap2 (fieldSpecMap k L f))
    (I : X.IdealSheafData) (r : ℕ) :
    iteratedDerivIdealSheaf L hDimY r (I.comap q)
      = (iteratedDerivIdealSheaf k structMap2 r I).comap q := by
  have hspec : fieldSpecMap k L f = Spec.map (CommRingCat.ofHom f) := rfl
  rw [hspec] at hq
  obtain ⟨e, hfst, hsnd⟩ :
      ∃ e : Y ≅ pullback structMap2 (Spec.map (CommRingCat.ofHom f)),
        e.hom ≫ pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f)) = q ∧
          e.hom ≫ pullback.snd structMap2 (Spec.map (CommRingCat.ofHom f)) = hDimY :=
    ⟨hq.isoPullback, hq.isoPullback_hom_fst, hq.isoPullback_hom_snd⟩
  clear hq
  subst hfst
  subst hsnd
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have key := iterated_deriv_field_base_change structMap2 (CommRingCat.ofHom f) r I
  have h2 := iterated_deriv_ideal_sheaf_smooth_comap L
      (pullback.snd structMap2 (Spec.map (CommRingCat.ofHom f))) e.hom r
      (I.comap (pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f))))
  have hc1 : I.comap (e.hom ≫ pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f)))
      = (I.comap (pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  have hComapEq : (iteratedDerivIdealSheaf k structMap2 r I).comap
        (e.hom ≫ pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f)))
      = ((iteratedDerivIdealSheaf k structMap2 r I).comap
          (pullback.fst structMap2 (Spec.map (CommRingCat.ofHom f)))).comap e.hom := by
    simp [AlgebraicGeometry.Scheme.IdealSheafData.comap_comp]
  rw [hc1, hComapEq, h2, key]

theorem deriv_ideal_commutes_base_change : derivIdealCommutesWithBaseChange.{u} := by
  unfold derivIdealCommutesWithBaseChange
  intros
  apply iterated_deriv_ideal_base_change <;> assumption

theorem differential_power_base_change (T : ResolutionProblem.{u}) (hV : T.Valid3)
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (T.baseChange2 K f).structureMap2)
    (hB : T.DifferentialPowerCondition hV.locallyOfFiniteType) :
    (T.baseChange2 K f).DifferentialPowerCondition hft := by
  have : CharZero T.base := f.charZero
  have hLocallyFiniteType6 : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hV.locallyOfFiniteType
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
    clear hB
    cases hV
    assumption
  have hLocFinType : AlgebraicGeometry.LocallyOfFiniteType
      (CategoryTheory.Limits.pullback.snd T.structureMap2
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f))) := hft
  have hB' : SchemeGeometry.IteratedIdealPowerBound T.base T.structureMap2 T.ideal T.mult := hB
  have hgoal : SchemeGeometry.IteratedIdealPowerBound K
      (CategoryTheory.Limits.pullback.snd T.structureMap2
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))
      (T.ideal.comap (CategoryTheory.Limits.pullback.fst T.structureMap2
        (AlgebraicGeometry.Spec.map (CommRingCat.ofHom f)))) T.mult := by
    apply SchemeGeometry.iteratedIdealPowerBound_of_pow_le
    intro i hi
    rw [SchemeGeometry.iterated_deriv_field_base_change (L := K) T.structureMap2
        (CommRingCat.ofHom f) i T.ideal,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    apply AlgebraicGeometry.Scheme.IdealSheafData.comap_mono
    exact SchemeGeometry.IteratedIdealPowerBound.iterated_deriv_ideal_sheaf_pow_le T.base T.structureMap2 hB' hi
  exact hgoal

theorem remove_unit_boundary : CoordinateCoverStage.RemoveUnitPreservesStandard.{u} := by
  intro T hV
  have key : ∀ L : List T.scheme.IdealSheafData,
      ResolutionProblem.BoundaryEquiv T.boundary L → (T.withBoundary L).Valid3 := by
    intro L hL
    have hL' := hL.symm
    apply ResolutionProblem.standard_under_boundary_equiv <;> assumption
  rw [CoordinateCoverResolution.removeUnitBoundary_eq]
  apply key
  rw [ResolutionProblem.boundary_equiv_iff]
  simp [ResolutionProblem.removeUnitIdeals, List.filter_filter]
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem drop_trivial_cons_top {X : Scheme.{u}}
    (L : List X.IdealSheafData) :
    SchemeGeometry.dropTrivial ((⊤ : X.IdealSheafData) :: L) = SchemeGeometry.dropTrivial L := by
  simp [SchemeGeometry.dropTrivial]

private theorem drop_trivial_cons_of_ne_top2 {X : Scheme.{u}}
    {D : X.IdealSheafData} (hD : D ≠ ⊤) (L : List X.IdealSheafData) :
    SchemeGeometry.dropTrivial (D :: L) = D :: SchemeGeometry.dropTrivial L := by
  simp [SchemeGeometry.dropTrivial, hD]

private theorem drop_trivial_map_filter_append {X Y : Scheme.{u}}
    (f : X.IdealSheafData → Y.IdealSheafData) (hf : f ⊤ = ⊤)
    (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (R : List Y.IdealSheafData) (L : List X.IdealSheafData) :
    SchemeGeometry.dropTrivial (List.map f (List.filter p L) ++ R)
      = SchemeGeometry.dropTrivial (List.map f L ++ R) := by
  induction L with
  | nil => rfl
  | cons D L ih =>
      by_cases hPredTrue : p D = true
      · rw [List.filter_cons, if_pos hPredTrue, List.map_cons, List.map_cons,
          List.cons_append, List.cons_append]
        by_cases hTop16 : f D = ⊤
        · rw [hTop16, drop_trivial_cons_top, drop_trivial_cons_top]
          exact ih
        · rw [drop_trivial_cons_of_ne_top2 hTop16, drop_trivial_cons_of_ne_top2 hTop16, ih]
      · have hDTop : D = ⊤ := hp D (by simpa using hPredTrue)
        rw [List.filter_cons, if_neg hPredTrue, List.map_cons, List.cons_append, hDTop, hf,
          drop_trivial_cons_top]
        exact ih

private theorem drop_trivial_boundary_list_filter {X : Scheme.{u}}
    (d : BlowupSequenceData X) (p : X.IdealSheafData → Bool)
    (hp : ∀ D : X.IdealSheafData, p D = false → D = ⊤)
    (L : List X.IdealSheafData) (i : ℕ) :
    SchemeGeometry.dropTrivial (d.boundaryList2 (List.filter p L) i)
      = SchemeGeometry.dropTrivial (d.boundaryList2 L i) := by
  rw [BlowupSequenceData.boundary_list_eq_map_append_nil d (List.filter p L) i,
    BlowupSequenceData.boundary_list_eq_map_append_nil d L i]
  exact drop_trivial_map_filter_append (d.strictTransformAt i)
    (d.strict_transform_top i) p hp (d.boundaryList2 [] i) L

theorem marked_admissible_restore_units (T : ResolutionProblem.{u}) (_hV : T.Valid3)
    (d : BlowupSequenceData T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ)
    (h : d.MarkedAdmissible T.structureMap2 I m (CoordinateCoverResolution.removeUnitBoundary T).boundary) :
    d.MarkedAdmissible T.structureMap2 I m T.boundary := by
  refine ⟨h.factorization2, h.stepValid, h.smooth_component_union_center, ?_⟩
  intro i hi
  have key : SchemeGeometry.dropTrivial (d.boundaryList2 (CoordinateCoverResolution.removeUnitBoundary T).boundary i)
      = SchemeGeometry.dropTrivial (d.boundaryList2 T.boundary i) := by
    rw [CoordinateCoverResolution.removeUnitBoundary_boundary]
    refine drop_trivial_boundary_list_filter d _ ?_ T.boundary i
    intro D hD
    simpa using hD
  exact center_normal_crossings_of_drop_trivial_eq _ _ _ _ key (h.component_union_has_normal_crossings i hi)

theorem restore_unit_marked_admissibility : CoordinateCoverStage.RestoreUnitMarkedAdmissibility.{u} := by
  intro T hV d h
  exact marked_admissible_restore_units T hV d T.ideal T.mult h

theorem auxiliary_center_condition_of_local : AuxiliaryCenterConditionIsLocal.{u} := by
  intro k _ W p N μ Mem Z h
  exact SchemeGeometry.AuxiliaryCenterCondition.ofLocal (fun z _ => (h z).choose)
    (fun z _ => (h z).choose_spec.1) (fun z _ => (h z).choose_spec.2)

theorem smooth_cartier_divisor_pullback : SmoothCartierDivisorPullback.{u} := by
  unfold SchemeGeometry.SmoothCartierDivisorPullback
  intros
  exact SchemeGeometry.smooth_cartier_comap_of_mem_snc _ _ _
      (SchemeGeometry.snc_singleton_smooth_cartier_divisor _ _ (by assumption)) _
      (List.mem_singleton_self _)

theorem coordinate_ideal_smooth_pullback : CoordinateResolutionPullback.CoordinateIdealSmoothPullback.{u} :=
  coordinate_pullback_of_cartier smooth_cartier_divisor_pullback.{u}

theorem adapted_hypersurface_etale_pullback : AdaptedHypersurfaceEtalePullback.{u} := by
  unfold AdaptedHypersurfaceEtalePullback
  intros
  apply SchemeGeometry.IsAdaptedHypersurface.etale_pullback
  assumption

private theorem coefficient_penultimate_of_max_order (htf : WeightedDerivativeIdealTheory.{u})
    (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (I : X.IdealSheafData) (m : ℕ)
    (hm : 1 ≤ m) (hmax : SchemeGeometry.HasMaximalOrder I m) :
    SchemeGeometry.PenultimateProductContainment k p (SchemeGeometry.coefficientIdeal k p I m) (SchemeGeometry.coefficientWeight2 m) := by
  apply SchemeGeometry.penultimateProductContainment_of_le
  rw [SchemeGeometry.penultimateIdeal_eq_iterate, SchemeGeometry.coefficient_ideal_def]
  exact htf.weighted_ideal_derivative_absorption k X p I m hm hmax
    (SchemeGeometry.coefficientWeight2 m) (SchemeGeometry.one_le_coefficient_weight m)

theorem coefficient_penultimate_containment (htf : WeightedDerivativeIdealTheory.{u}) :
    CoordinateResolutionPullback.CoefficientPenultimateContainment.{u} := by
  unfold SchemeGeometry.CoordinateResolutionPullback.CoefficientPenultimateContainment
  intros
  apply coefficient_penultimate_of_max_order htf
  all_goals assumption

theorem standard_with_single_cartier_boundary (T : ResolutionProblem.{u}) (hV : T.Valid3)
    {Y : Scheme.{u}} (e : Y ⟶ T.scheme) [AlgebraicGeometry.IsClosedImmersion e]
    (hD : IsSmoothEffectiveCartierDivisor T.structureMap2 (Scheme.Hom.ker e)) :
    (T.withBoundary [Scheme.Hom.ker e]).Valid3 := by
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
    cases hV
    assumption
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hKerProp : SchemeGeometry.IsSimpleNormalCrossings T.structureMap2 [Scheme.Hom.ker e] :=
    SchemeGeometry.snc_singleton_smooth_cartier_divisor T.structureMap2 (Scheme.Hom.ker e) hD
  cases hV
  constructor <;> assumption

private theorem filter_nonunit_eq_remove_unit_ideals {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry.CoordinateCoverStage.filterNonunitBoundary L = SchemeGeometry.ResolutionProblem.removeUnitIdeals L := by
  unfold SchemeGeometry.CoordinateCoverStage.filterNonunitBoundary SchemeGeometry.ResolutionProblem.removeUnitIdeals
  congr 1
  funext D
  by_cases hD : D = ⊤ <;> simp [hD]

private theorem pullback_without_units_eq_reduced (S : SchemeGeometry.ResolutionProblem.{u})
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme) [AlgebraicGeometry.Smooth q] :
    SchemeGeometry.CoordinateCoverStage.pullbackWithoutUnitBoundary S q = SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q := by
  unfold SchemeGeometry.CoordinateCoverStage.pullbackWithoutUnitBoundary SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem
  rw [filter_nonunit_eq_remove_unit_ideals]
  rfl

theorem coordinate_resolution_smooth_pullback2 (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) :
    CoordinateCoverStage.CoordinateResolutionSmoothPullback hinv P A := by
  unfold SchemeGeometry.CoordinateCoverStage.CoordinateResolutionSmoothPullback
  intro hCoverCenter hSmoothEtale hMainBound3 hAdm hmono B hspec hshift T T' hPLe hPLeT S hV hO hDimMono H hH hHCompat hSupp
    X' q hSmooth31 hV' hDimLe17 hBaseChange20 hPullbackHyp
  have : AlgebraicGeometry.Smooth q := hSmooth31
  have heq : SchemeGeometry.CoordinateCoverStage.pullbackWithoutUnitBoundary S q = SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q :=
    pullback_without_units_eq_reduced S q
  have hV2 : (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).Valid3 := by
    rw [← heq]; exact hV'
  have hDimLe : (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).dim ≤ T'.dim := by
    rw [← heq]; exact hDimLe17
  have hFinTypeAll : ∀ [inst : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2],
      SchemeGeometry.IsAdaptedHypersurface (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).base
        (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2 (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).ideal
        (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).mult (H.comap q) := by
    intro inst
    have hLFT : AlgebraicGeometry.LocallyOfFiniteType
        (SchemeGeometry.CoordinateCoverStage.pullbackWithoutUnitBoundary S q).structureMap2 := inst
    exact SchemeGeometry.CoordinateCoverStage.adapted_hypersurface_of_heq heq.symm inst hLFT
      (H.comap q) (H.comap q) HEq.rfl hBaseChange20
  have hBoundaryValid : SchemeGeometry.IsSimpleNormalCrossings (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q).structureMap2
      [H.comap q] :=
    SchemeGeometry.CoordinateCoverStage.snc_of_boundary_heq heq.symm [H.comap q] [H.comap q]
      HEq.rfl hPullbackHyp
  have hStage := SchemeGeometry.CoordinateCoverStage.indexed_coordinate_pullback.{u, u} hCoverCenter
    hSmoothEtale hMainBound3 hAdm hinv P hmono A B hspec hshift T T' hPLe hPLeT S hV hO hDimMono hSupp H hH hHCompat q hV2
    hDimLe hFinTypeAll hBoundaryValid
  have hResolution : (SchemeGeometry.CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T'
        (SchemeGeometry.CoordinateCoverStage.indexedRecursiveResolutions A T')
        (SchemeGeometry.CoordinateCoverStage.pullbackWithoutUnitBoundary S q) (H.comap q)).toPrincipalization2.toBlowupSequence2
      = (SchemeGeometry.CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T' (SchemeGeometry.CoordinateCoverStage.indexedRecursiveResolutions A T')
        (SchemeGeometry.BoundaryPullbackComparison.reducedPullbackProblem S q) (H.comap q)).toPrincipalization2.toBlowupSequence2 :=
    eq_of_heq (SchemeGeometry.CoordinateCoverStage.resolve_coordinate_sequence_heq hinv T'
      (SchemeGeometry.CoordinateCoverStage.indexedRecursiveResolutions A T') heq (H.comap q) (H.comap q) HEq.rfl)
  exact Eq.mpr (congrArg (fun z => SchemeGeometry.isPullbackAfterOmittingEmptyCenters q z
    (SchemeGeometry.CoordinateCoverResolution.resolveWithCoordinateIdeal hinv T (SchemeGeometry.CoordinateCoverStage.indexedRecursiveResolutions A T) S
      H).toPrincipalization2.toBlowupSequence2) hResolution) hStage

theorem hypersurface_comparison_hypotheses : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.penultimate_transform_existence_holds.{u}
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.center_support_maps_to_orderLocus
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.iterated_power_bound_comap_smooth
  · intro V W f hf hN hdim
    have : AlgebraicGeometry.Etale f := hf
    have : AlgebraicGeometry.IsLocallyNoetherian W := hN
    exact SchemeGeometry.schemeDimNat_le_of_etale f hdim
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.marked_stages_locally_noetherian
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.blowup_lift_agreement_holds.{u}
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.le_smooth_center_of_support_subset2
  · exact etale_hypersurface_comparison.{u}
  · exact SchemeGeometry.ResolutionAuxiliaryFacts.is_sequence_pullback
  · intro T hV Y q h hSmooth31 hqc hq
    have : AlgebraicGeometry.Smooth h := hSmooth31
    have : AlgebraicGeometry.QuasiCompact q := hqc
    exact ResolutionProblem.pullback_isStandard_of_smooth T hV Y q h hq

theorem cover_center_hypotheses : CoverCenterHypotheses.{u} :=
  SchemeGeometry.AdaptedHypersurfaceComparison.coverCenterHypotheses_of_components.{u} weighted_derivative_theory_holds.{u} SchemeGeometry.stage_dimension_bound.{u}
    smoothPullbackPreservesStandard.{u}

theorem bounded_order_base_change_stability (P : ℕ → Prop) : BoundedOrderBaseChangeStability.{u} P := by
  unfold SchemeGeometry.BoundedOrderBaseChangeStability
  intro T L _ _ f hV hP hO hB
  have : CharZero T.base := f.charZero
  refine ⟨ResolutionProblem.base_change_isStandard T hV L f, ?_, ?_, ?_⟩
  · rw [ResolutionProblem.dim_baseChange_eq T hV L f]
    exact hP
  · intro y
    have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
      cases hV
      assumption
    have := hSmooth31
    have key := SchemeGeometry.order_at_field_base_change (k := T.base) (L := L) T.structureMap2
      (CommRingCat.ofHom f) T.ideal y
    exact key.trans_le (hO _)
  · intro hft
    exact differential_power_base_change T hV L f hft (hB _)

theorem stage_cover_center_hypotheses (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A : ℕ → ResolutionAlgorithm.{u}) (L : ResolutionAlgorithm.{u})
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L) :
    CoordinateCoverStage.CoverCenterHypotheses hinv (fun d => d ≤ n) A := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ n → a ≤ n := fun _ _ hab hb => le_trans hab hb
  have hCoverCenter : CoverCenterHypotheses.{u} := cover_center_hypotheses
  have hSmoothEtale : AdaptedHypersurfaceComparison.HypersurfaceComparisonHypotheses.{u} := hypersurface_comparison_hypotheses
  have hopen : ∀ (k : Type u) [Field k], SchemeGeometry.OpenImmersionCompatibility k :=
    fun k inst => @SchemeGeometry.open_immersion_compat_axioms k inst
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro T h i hi
    exact SchemeGeometry.BoundarySeparation.coefficient_cover_centers_ne_top hCoverCenter hinv (fun d => d ≤ n) hmono A L
      hIdx8 T h i hi
  · intro T h hMult i hi
    exact SchemeGeometry.BoundarySeparation.aux_center_condition_coeff_cover_mult_one hCoverCenter hopen hinv
      (fun d => d ≤ n) hmono A L hIdx8 T h hMult i hi
  · intro T h
    exact SchemeGeometry.CoordinateCoverDescent.coefficient_cover_sequence_descends hCoverCenter hSmoothEtale hinv
      (fun d => d ≤ n) hmono A L hIdx8
      (coefficient_penultimate_containment weighted_derivative_theory_holds.{u}) coordinate_ideal_smooth_pullback.{u} T h
  · intro T h hTProp hMult Y q e hClosedImm3 _hq hD J hJ11 hIndexJ
    have : AlgebraicGeometry.IsClosedImmersion e := hClosedImm3
    exact SchemeGeometry.CoordinateCoverResolutionEquations.coefficient_pullback_one_of_cartier hCoverCenter hSmoothEtale hinv
      (fun d => d ≤ n) hmono A L hIdx8 T h hTProp hMult e hD J hIndexJ
      (standard_with_single_cartier_boundary T h.valid e hD)
  · intro T h
    exact SchemeGeometry.BoundarySeparation.coefficient_cover_order_locus_empty hCoverCenter hinv (fun d => d ≤ n) hmono
      A L hIdx8 T h

theorem cover_marked_admissibility_descent (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop)
    (A : ℕ → ResolutionAlgorithm.{u}) :
    CoordinateCoverStage.CoverMarkedAdmissibilityDescent hinv P A := by
  unfold SchemeGeometry.CoordinateCoverStage.CoverMarkedAdmissibilityDescent
  intro T h d hd
  have hWitness : T.Valid3 := h.valid
  have hcz : CharZero T.base := by
    cases hWitness
    assumption
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
    cases hWitness
    assumption
  have hLocallyFiniteType6 : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hWitness.locallyOfFiniteType
  have hsurj : AlgebraicGeometry.Surjective (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
    SchemeGeometry.CoordinateCoverStage.surjective_coefficient_cover_projection weighted_derivative_theory_holds.{u} T h
  have hOpenImmersion : SchemeGeometry.CoordinateCoverStage.IsLocallyOpenImmersion
      (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
    SchemeGeometry.CoefficientCoverGeometry.cover_projection_locally_open T hWitness
  have hMult : 1 ≤ SchemeGeometry.CoordinateCoverResolutionEquations.problemCoefficientWeight T := SchemeGeometry.one_le_coefficient_weight T.mult
  have hCoverCenter : CoverCenterHypotheses.{u} := cover_center_hypotheses
  have hStageSpec2 := SchemeGeometry.CoordinateCoverStage.locally_noetherian_cover_and_base hinv A hCoverCenter T h d hd
  have hmax : SchemeGeometry.HasMaximalOrder T.ideal T.mult :=
    ⟨(SchemeGeometry.order_bounded_by_iff T.ideal T.mult).2 h.order_bound, h.locusNonempty⟩
  have key := SchemeGeometry.coefficient_ideal_marked_admissible hinv P A T h hOpenImmersion hMult d hd hStageSpec2.1 hStageSpec2.2
    (fun D i hi =>
      SchemeGeometry.CoordinateCoverStage.locally_open_immersion_cover_comp hinv A T h d D i hi)
  have hCoeffEq : SchemeGeometry.CoordinateCoverResolutionEquations.problemCoefficientIdeal T hWitness
      = SchemeGeometry.coefficientIdeal T.base T.structureMap2 T.ideal T.mult :=
    SchemeGeometry.CoordinateCoverResolutionEquations.problemCoefficientIdeal_eq T hWitness
  have htm : SchemeGeometry.CoordinateCoverResolutionEquations.problemCoefficientWeight T = SchemeGeometry.coefficientWeight2 T.mult := rfl
  have hDerivProp : d.MarkedAdmissible T.structureMap2 (SchemeGeometry.coefficientIdeal T.base T.structureMap2 T.ideal T.mult)
      (SchemeGeometry.coefficientWeight2 T.mult) T.boundary := by
    rw [← hCoeffEq, ← htm]
    exact key
  exact ((weighted_derivative_theory_holds.{u}.coefficient_ideal_properties T.base T.scheme T.structureMap2 T.ideal T.mult
    hWitness.one_le_mult hmax T.boundary d).1).mpr hDerivProp

private theorem cover_projection_surjective_flat (P : ℕ → Prop) :
    CoordinateCoverStage.CoverProjectionSurjectiveFlat.{u} P := by
  intro T h
  exact ⟨CoordinateCoverStage.surjective_coefficient_cover_projection weighted_derivative_theory_holds.{u} T h,
    CoordinateCoverStage.flat_coefficient_cover_projection2 T h⟩

private theorem property_pullback_snd_of_left
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hf : P f) :
    P (pullback.snd f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g) hf

private theorem property_pullback_fst_of_right
    {P : CategoryTheory.MorphismProperty Scheme.{u}}
    [CategoryTheory.MorphismProperty.IsStableUnderBaseChange P]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (hg : P g) :
    P (pullback.fst f g) :=
  CategoryTheory.MorphismProperty.of_isPullback (P := P)
    (CategoryTheory.IsPullback.of_hasPullback f g).flip hg

theorem cover_sequence_field_base_change
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u})
    (L : ResolutionAlgorithm.{u})
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hP' : ((T.baseChange2 K f).withBoundary E').dim ≤ n) :
    IsSequencePullback (pullback.fst T.structureMap2 (fieldSpecMap T.base K f))
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
        ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have hcz : CharZero T.base := f.charZero
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
    cases hV
    assumption
  have hFlat : AlgebraicGeometry.Flat (fieldSpecMap T.base K f) := inferInstance
  have hFlat3 : AlgebraicGeometry.Flat
      (pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) :=
    property_pullback_fst_of_right (P := @AlgebraicGeometry.Flat.{u}) _ _ hFlat
  have hPointProp2 : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
      orderAt ((T.baseChange2 K f).withBoundary E').ideal x
        = orderAt T.ideal ((pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) x) :=
    SchemeGeometry.order_at_field_base_change T.structureMap2 (CommRingCat.ofHom f) T.ideal
  have hOrderLocus : orderLocus ((T.baseChange2 K f).withBoundary E').ideal
      ((T.baseChange2 K f).withBoundary E').mult
      = (pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) ⁻¹' orderLocus T.ideal T.mult :=
    SchemeGeometry.order_locus_field_base_change T.structureMap2 (CommRingCat.ofHom f) T.ideal T.mult
  have hOrderBound12 : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
      orderAt ((T.baseChange2 K f).withBoundary E').ideal x
        ≤ ((((T.baseChange2 K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hPointProp2 x]
    exact hO _
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · have hChangedLocus : orderLocus ((T.baseChange2 K f).withBoundary E').ideal
        ((T.baseChange2 K f).withBoundary E').mult = ∅ := by
      rw [hOrderLocus, hemp]
      exact Set.preimage_empty
    refine SchemeGeometry.IsSequencePullback.of_length_zero _ _ _ ?_ ?_
    · exact SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
        ((T.baseChange2 K f).withBoundary E') hV' hP' hOrderBound12 hChangedLocus
    · exact SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hNonzero : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n) T := ⟨hP, hO, hNonzero, hV⟩
    have hEvalNe13 : (orderLocus ((T.baseChange2 K f).withBoundary E').ideal
        ((T.baseChange2 K f).withBoundary E').mult).Nonempty := by
      rw [hOrderLocus]
      exact Set.Nonempty.preimage hNonzero
        (SchemeGeometry.CoordinateCoverFieldBaseChange.base_change_fst_surjective T K f).1
    have hBaseChangeStage : CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
        ((T.baseChange2 K f).withBoundary E') := ⟨hP', hOrderBound12, hEvalNe13, hV'⟩
    have hStandard2 : (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).Valid3 := remove_unit_boundary.{u} T hV
    have hUnderlyingStage : CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n) (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) :=
      hyp.remove_unit_boundary remove_unit_boundary.{u}
    have hUnderlyingEq2 : SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary ((T.baseChange2 K f).withBoundary E')
        = (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f) :=
      SchemeGeometry.CoordinateCoverFieldBaseChange.remove_unit_boundary_base_change T K f E' hE
    have hUnderlyingBaseChangeStage : CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
        ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) := by
      rw [← hUnderlyingEq2]
      exact hBaseChangeStage.remove_unit_boundary remove_unit_boundary.{u}
    have hValid : ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
        (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)).Valid3 := hUnderlyingBaseChangeStage.valid
    have hCoverProp : (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
        ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid).Valid3 :=
      SchemeGeometry.BoundarySeparation.coefficient_cover_problem_standard cover_center_hypotheses (fun d => d ≤ n) _ hUnderlyingBaseChangeStage
    have hStandard8 : (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T)
        hStandard2).Valid3 :=
      SchemeGeometry.BoundarySeparation.coefficient_cover_problem_standard cover_center_hypotheses (fun d => d ≤ n) _ hUnderlyingStage
    have hCoverIdeal : ((SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T)
        hStandard2).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))).Valid3 :=
      ResolutionProblem.base_change_isStandard _ hStandard8 K
        (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))
    have hNoetherian : AlgebraicGeometry.IsNoetherian
        (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
          ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid).scheme := hCoverProp.is_noetherian
    have hNoetherian7 : AlgebraicGeometry.IsNoetherian
        ((SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))).scheme := hCoverIdeal.is_noetherian
    have hMapQuasiCompact : AlgebraicGeometry.QuasiCompact
        (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
          ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid) := by
      constructor
      intro U hU hScaledSum4
      have hns : TopologicalSpace.NoetherianSpace
          ↥(SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
            ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
              (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hBaseChangeQuasiCompact : AlgebraicGeometry.QuasiCompact
        ((SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))).structureMap2 := by
      constructor
      intro U hU hScaledSum4
      have hns : TopologicalSpace.NoetherianSpace
          ↥((SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T)
              hStandard2).baseChange2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
              (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))).scheme := inferInstance
      exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
    have hSndQuasiCompact : AlgebraicGeometry.QuasiCompact
        (pullback.snd
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
            ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
              (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid)
          (SchemeGeometry.CoordinateCoverFieldBaseChange.baseChangedCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))) :=
      property_pullback_snd_of_left (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
        hMapQuasiCompact
    have hSndEtale2 : AlgebraicGeometry.Etale
        (pullback.snd
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
            ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
              (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid)
          (SchemeGeometry.CoordinateCoverFieldBaseChange.baseChangedCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))) :=
      property_pullback_snd_of_left (P := @AlgebraicGeometry.Etale.{u}) _ _
        inferInstance
    have hCoverIdeal2 : ((SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T)
        hStandard2).baseChange2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.coefficientCoverBaseMap (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f))).dim ≤ (T.baseChange2 K f).dim := by
      rw [ResolutionProblem.dim_baseChange_eq _ hStandard8, ResolutionProblem.dim_baseChange_eq T hV]
      have h1 := SchemeGeometry.CoefficientCoverGeometry.coefficient_cover_dim_le (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2
      rw [SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary_dim] at h1
      exact h1
    have hDimEq7 := SchemeGeometry.schemeDimNat_le_of_etale
      (pullback.snd
        (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
          ((SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).baseChange2 K
            (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)) hValid)
        (SchemeGeometry.CoordinateCoverFieldBaseChange.baseChangedCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2 K
          (SchemeGeometry.CoordinateCoverFieldBaseChange.removeUnitBoundaryBaseMap T K f)))
      hCoverIdeal.topologicalKrullDim_lt_top
    exact SchemeGeometry.CoordinateCoverFieldBaseChange.cover_algorithm_base_change_of_bounds
      cover_center_hypotheses hypersurface_comparison_hypotheses (coefficient_penultimate_containment weighted_derivative_theory_holds.{u})
      coordinate_ideal_smooth_pullback.{u} deriv_ideal_commutes_base_change.{u} standard_field_base_change.{u} order_at_field_base_change2.{u}
      SchemeGeometry.CoordinateCoverFieldBaseChange.adapted_snc_field_base_change.{u} hinv (fun d => d ≤ n)
      (fun _ _ hab hb => le_trans hab hb) A L hIdx8 (bounded_order_base_change_stability (fun d => d ≤ n))
      (stage_cover_center_hypotheses hinv n A L hIdx8) (cover_marked_admissibility_descent hinv (fun d => d ≤ n) A)
      (cover_projection_surjective_flat (fun d => d ≤ n)) remove_unit_boundary.{u} restore_unit_marked_admissibility.{u}
      T hV hP hO K f E' hE hV' hP' hCoverIdeal2
      (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hSndQuasiCompact hBaseChangeQuasiCompact)
      (le_trans hDimEq7 hCoverIdeal2)

private theorem coordinate_cover_center_ne_top
    (hinv : IsoTransportAxioms.{u}) (P : ℕ → Prop) (A : ℕ → ResolutionAlgorithm.{u})
    (hCoverCenter2 : CoordinateCoverStage.CoverCenterHypotheses hinv P A)
    (hCoverCompat2 : CoordinateCoverStage.CoverMarkedAdmissibilityDescent hinv P A)
    (S : ResolutionProblem.{u}) (hS : CoordinateCoverStage.StageHypotheses2 P S) :
    ∀ i < (CoordinateCoverStage.coordinateCoverAlgorithm hinv A S).toBlowupSequence2.length,
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A S).toBlowupSequence2.center i ≠ ⊤ := by
  obtain ⟨d, hpb, heq⟩ :=
    SchemeGeometry.CoordinateCoverStage.exists_descended_algorithm_sequence hCoverCenter2 hCoverCompat2 remove_unit_boundary.{u}
      restore_unit_marked_admissibility.{u} S hS
  rw [heq]
  exact hpb.centers_ne_top_of_pullback
    (hCoverCenter2.center_ne_top _ (hS.remove_unit_boundary remove_unit_boundary.{u}))

theorem cover_reindexed_field_base_change
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u})
    (L : ResolutionAlgorithm.{u})
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (K : Type u) [Field K] [CharZero K] (f : T.base →+* K)
    (E' : List (T.baseChange2 K f).scheme.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.baseChange2 K f).boundary E')
    (hV' : ((T.baseChange2 K f).withBoundary E').Valid3)
    (hP' : ((T.baseChange2 K f).withBoundary E').dim ≤ n)
    (hOrderBound11 : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
      orderAt ((T.baseChange2 K f).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    isPullbackAfterOmittingEmptyCenters (pullback.fst T.structureMap2 (fieldSpecMap T.base K f))
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
        ((T.baseChange2 K f).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have hstrict := cover_sequence_field_base_change hinv n A L hIdx8 T hV hP hO K f
    E' hE hV' hP'
  have hMult : ((T.baseChange2 K f).withBoundary E').mult = T.mult := by
    rw [ResolutionProblem.with_boundary_mult, ResolutionProblem.base_change_mult]
  have hIdealComap : ((T.baseChange2 K f).withBoundary E').ideal
      = T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) := by
    rw [ResolutionProblem.with_boundary_ideal, ResolutionProblem.base_change_ideal]
  have hPointProp : ∀ x : ↥((T.baseChange2 K f).withBoundary E').scheme,
      orderAt ((T.baseChange2 K f).withBoundary E').ideal x
        ≤ ((((T.baseChange2 K f).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hMult]
    exact hOrderBound11 x
  by_cases hemp : SchemeGeometry.orderLocus ((T.baseChange2 K f).withBoundary E').ideal
      ((T.baseChange2 K f).withBoundary E').mult = ∅
  · have hlen' : (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
        ((T.baseChange2 K f).withBoundary E')).length = 0 :=
      SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
        ((T.baseChange2 K f).withBoundary E') hV' hP' hPointProp hemp
    have hComapLocusEmpty : SchemeGeometry.orderLocus
        (T.ideal.comap (pullback.fst T.structureMap2 (fieldSpecMap T.base K f))) T.mult = ∅ := by
      rw [hIdealComap, hMult] at hemp
      exact hemp
    have : AlgebraicGeometry.Surjective (pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) :=
      SchemeGeometry.CoordinateCoverFieldBaseChange.base_change_fst_surjective T K f
    have hOriginalLocusEmpty : SchemeGeometry.orderLocus T.ideal T.mult = ∅ :=
      SchemeGeometry.order_locus_empty_of_comap_surjective
        (pullback.fst T.structureMap2 (fieldSpecMap T.base K f)) T.ideal T.mult hComapLocusEmpty
    have hlen : (CoordinateCoverStage.coordinateCoverAlgorithm hinv A T).length = 0 :=
      SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A T hV hP hO
        hOriginalLocusEmpty
    exact SchemeGeometry.trimmed_pullback_of_lengths_zero _ _ _ hlen' hlen
  · have hChangedStage : CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
        ((T.baseChange2 K f).withBoundary E') :=
      ⟨hP', hPointProp, Set.nonempty_iff_ne_empty.mpr hemp, hV'⟩
    have hct := coordinate_cover_center_ne_top hinv (fun d => d ≤ n) A
      (stage_cover_center_hypotheses hinv n A L hIdx8) (cover_marked_admissibility_descent hinv (fun d => d ≤ n) A)
      ((T.baseChange2 K f).withBoundary E') hChangedStage
    exact (hstrict.trim_unit_centers).of_sequence_iso
      (SchemeGeometry.BlowupSequence2.trim_iso_of_centers_ne_top _ hct)

private theorem remove_unit_ideals_idempotent {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry.ResolutionProblem.removeUnitIdeals (SchemeGeometry.ResolutionProblem.removeUnitIdeals L)
      = SchemeGeometry.ResolutionProblem.removeUnitIdeals L := by
  simp [SchemeGeometry.ResolutionProblem.removeUnitIdeals, List.filter_filter]

private theorem filter_nonunit_boundary_equiv {X : Scheme.{u}} (L : List X.IdealSheafData) :
    SchemeGeometry.ResolutionProblem.BoundaryEquiv (SchemeGeometry.CoordinateCoverStage.filterNonunitBoundary L) L := by
  rw [SchemeGeometry.ResolutionProblem.boundary_equiv_iff, filter_nonunit_eq_remove_unit_ideals]
  exact remove_unit_ideals_idempotent L

private theorem standard_of_boundary_equiv (S : SchemeGeometry.ResolutionProblem.{u})
    (E F : List S.scheme.IdealSheafData)
    (hV : (S.withBoundary E).Valid3)
    (hFE : SchemeGeometry.ResolutionProblem.BoundaryEquiv F E) :
    (S.withBoundary F).Valid3 := by
  have hEF : SchemeGeometry.ResolutionProblem.BoundaryEquiv E F := hFE.symm
  have h2 : ((S.withBoundary E).withBoundary F).Valid3 := by
    apply SchemeGeometry.ResolutionProblem.standard_under_boundary_equiv <;> assumption
  exact h2

theorem cover_reindexed_smooth_pullback
    (hinv : IsoTransportAxioms.{u}) (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u})
    (L : ResolutionAlgorithm.{u})
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : BoundaryIndexShiftCompatibility (fun d => d ≤ n) A)
    (T : ResolutionProblem.{u}) (hV : T.Valid3) (hP : T.dim ≤ n)
    (hO : ∀ x : ↥T.scheme, orderAt T.ideal x ≤ (T.mult : ℕ∞))
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h] (hq : h ≫ T.structureMap2 = q)
    (E' : List Y.IdealSheafData)
    (hE : ResolutionProblem.BoundaryEquiv (T.pullbackAlong Y q h).boundary E')
    (hV' : ((T.pullbackAlong Y q h).withBoundary E').Valid3)
    (hP' : ((T.pullbackAlong Y q h).withBoundary E').dim ≤ n)
    (hOrderBound11 : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x ≤ (T.mult : ℕ∞)) :
    isPullbackAfterOmittingEmptyCenters h
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
        ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2
      (CoordinateCoverStage.coordinateCoverAlgorithm hinv A T).toBlowupSequence2 := by
  have hcz : CharZero T.base := by
    cases hV
    assumption
  have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
    cases hV
    assumption
  have hFlat3 : AlgebraicGeometry.Flat h := inferInstance
  have hChangedIdeal : ((T.pullbackAlong Y q h).withBoundary E').ideal = T.ideal.comap h :=
    (SchemeGeometry.ResolutionProblem.with_boundary_ideal (T.pullbackAlong Y q h) E').trans
      (SchemeGeometry.ResolutionProblem.pullback_along_ideal T Y q h)
  have hChangedMult : ((T.pullbackAlong Y q h).withBoundary E').mult = T.mult :=
    (SchemeGeometry.ResolutionProblem.with_boundary_mult (T.pullbackAlong Y q h) E').trans
      (SchemeGeometry.ResolutionProblem.pullback_along_mult T Y q h)
  have hOrderBound12 : ∀ x : ↥((T.pullbackAlong Y q h).withBoundary E').scheme,
      orderAt ((T.pullbackAlong Y q h).withBoundary E').ideal x
        ≤ ((((T.pullbackAlong Y q h).withBoundary E').mult : ℕ) : ℕ∞) := by
    intro x
    rw [hChangedMult]
    exact hOrderBound11 x
  have hStageN : SchemeGeometry.CoordinateCoverStage.EmptyOrderLocusPullback hinv (fun d => d ≤ n) A := by
    unfold SchemeGeometry.CoordinateCoverStage.EmptyOrderLocusPullback
    intros
    apply SchemeGeometry.CoordinateCoverStage.pullback_empty_of_empty_order_locus hinv
      (fun d => d ≤ n) A
    all_goals assumption
  by_cases hemp : orderLocus T.ideal T.mult = ∅
  · have hChangedLocus : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
        ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
      rw [hChangedIdeal, hChangedMult]
      exact SchemeGeometry.CoordinateCoverStage.smooth_comap_order_locus_empty T hV h hemp
    refine SchemeGeometry.trimmed_pullback_of_lengths_zero h _ _ ?_ ?_
    · exact SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
        ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hOrderBound12 hChangedLocus
    · exact SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
        T hV hP hO hemp
  · have hNonzero : (orderLocus T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hyp : SchemeGeometry.CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n) T := ⟨hP, hO, hNonzero, hV⟩
    by_cases hChangedLocus : orderLocus (T.ideal.comap h) T.mult = ∅
    · have hChangedLocusAux : orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult = ∅ := by
        rw [hChangedIdeal, hChangedMult]
        exact hChangedLocus
      have hz : (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).length = 0 :=
        SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A
          ((T.pullbackAlong Y q h).withBoundary E') hV' hP' hOrderBound12 hChangedLocusAux
      exact SchemeGeometry.CoordinateCoverStage.pullback_empty_of_empty_order_locus hinv
        (fun d => d ≤ n) A T hyp Y h
        (CoordinateCoverStage.coordinateCoverAlgorithm hinv A
          ((T.pullbackAlong Y q h).withBoundary E')).toBlowupSequence2 hz hChangedLocus
    · have hEvalNe13 : (orderLocus ((T.pullbackAlong Y q h).withBoundary E').ideal
          ((T.pullbackAlong Y q h).withBoundary E').mult).Nonempty := by
        rw [hChangedIdeal, hChangedMult]
        exact Set.nonempty_iff_ne_empty.mpr hChangedLocus
      have hStage4 : SchemeGeometry.CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
          ((T.pullbackAlong Y q h).withBoundary E') := ⟨hP', hOrderBound12, hEvalNe13, hV'⟩
      have hStandard2 : (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T).Valid3 := remove_unit_boundary.{u} T hV
      have hTransformedStandard : (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E').Valid3 := by
        unfold SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary
        exact standard_of_boundary_equiv (T.pullbackAlong Y q h) E'
          (SchemeGeometry.CoordinateCoverStage.filterNonunitBoundary E') hV' (filter_nonunit_boundary_equiv E')
      have hStageAux2 : SchemeGeometry.CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
          (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') :=
        ⟨hP', hOrderBound12, hEvalNe13, hTransformedStandard⟩
      have hUnderlyingStage : SchemeGeometry.CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n)
          (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) := hyp.remove_unit_boundary remove_unit_boundary.{u}
      have hStandard8 : (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
          (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).Valid3 :=
        SchemeGeometry.BoundarySeparation.coefficient_cover_problem_standard cover_center_hypotheses (fun d => d ≤ n) _ hUnderlyingStage
      have hValidStage : (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
          (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard).Valid3 :=
        SchemeGeometry.BoundarySeparation.coefficient_cover_problem_standard cover_center_hypotheses (fun d => d ≤ n) _ hStageAux2
      have hNoetherian7 : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
            (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).scheme := hStandard8.is_noetherian
      have hNoetherian2 : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
            (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard).scheme :=
        hValidStage.is_noetherian
      have hSchemeNoetherian : AlgebraicGeometry.IsNoetherian
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCover
            (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard).coverScheme :=
        hValidStage.is_noetherian
      have hLocallyNoetherian2 : AlgebraicGeometry.IsLocallyNoetherian
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCover
            (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard).coverScheme :=
        inferInstance
      have hStandardQuasiCompact : AlgebraicGeometry.QuasiCompact
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
            (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).structureMap2 := by
        constructor
        intro U hU hScaledSum4
        have hns : TopologicalSpace.NoetherianSpace
            ↥(SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
              (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2).scheme := inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hQuasiCompact : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.CategoryStruct.comp
            (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
              (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard) h) := by
        constructor
        intro U hU hScaledSum4
        have hns : TopologicalSpace.NoetherianSpace
            ↥(SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProblem
              (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard).scheme :=
          inferInstance
        exact @TopologicalSpace.NoetherianSpace.isCompact _ _ hns _
      have hSndQuasiCompact : AlgebraicGeometry.QuasiCompact
          (CategoryTheory.Limits.pullback.snd
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
                (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard) h)
            (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) :=
        property_pullback_snd_of_left (P := @AlgebraicGeometry.QuasiCompact.{u}) _ _
          hQuasiCompact
      have hFstEtale2 : AlgebraicGeometry.Etale
          (CategoryTheory.Limits.pullback.fst
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
                (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard) h)
            (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2)) :=
        property_pullback_fst_of_right (P := @AlgebraicGeometry.Etale.{u}) _ _
          (SchemeGeometry.CoordinateCoverResolutionEquations.etale_coefficient_cover_projection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2)
      have hDimEq7 := SchemeGeometry.schemeDimNat_le_of_etale
        (CategoryTheory.Limits.pullback.fst
          (CategoryTheory.CategoryStruct.comp
            (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
              (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard) h)
          (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
        hValidStage.topologicalKrullDim_lt_top
      have hTransformedDim : (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E').dim
          = (T.pullbackAlong Y q h).dim := rfl
      have hPullbackProp2 : SchemeGeometry.schemeDimNat
          (CategoryTheory.Limits.pullback
            (CategoryTheory.CategoryStruct.comp
              (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection
                (SchemeGeometry.CoordinateCoverStage.pullbackWithFilteredBoundary T q h E') hTransformedStandard) h)
            (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T) hStandard2))
          ≤ (T.pullbackAlong Y q h).dim := by
        refine le_trans hDimEq7 ?_
        refine le_trans (SchemeGeometry.CoefficientCoverGeometry.coefficient_cover_dim_le _ hTransformedStandard) ?_
        exact le_of_eq hTransformedDim
      exact SchemeGeometry.CoordinateCoverStage.coordinate_cover_smooth_pullback
        hinv (fun d => d ≤ n) (fun _ _ hab hb => le_trans hab hb) A L hIdx8 hshift
        cover_center_hypotheses hypersurface_comparison_hypotheses (coefficient_penultimate_containment weighted_derivative_theory_holds.{u})
        coordinate_ideal_smooth_pullback.{u} (coordinate_resolution_smooth_pullback2 hinv (fun d => d ≤ n) A) hStageN
        (stage_cover_center_hypotheses hinv n A L hIdx8) (cover_marked_admissibility_descent hinv (fun d => d ≤ n) A)
        (cover_projection_surjective_flat (fun d => d ≤ n)) remove_unit_boundary.{u} restore_unit_marked_admissibility.{u}
        T hV hP hO q h hq E' hE hV' hP' hStandard2 hTransformedStandard
        (MorphismProperty.comp_mem (@AlgebraicGeometry.QuasiCompact.{u}) _ _ hSndQuasiCompact hStandardQuasiCompact)
        hPullbackProp2

theorem cover_descent_hypotheses (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A : ℕ → ResolutionAlgorithm.{u}) (L : ResolutionAlgorithm.{u})
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : BoundaryIndexShiftCompatibility (fun d => d ≤ n) A) :
    CoordinateCoverStage.CoverDescentHypotheses hinv (fun d => d ≤ n) A L := by
  have hCoverCenter : CoverCenterHypotheses.{u} := cover_center_hypotheses
  have hStageInvariant : CoordinateCoverStage.CoverCenterHypotheses hinv (fun d => d ≤ n) A :=
    stage_cover_center_hypotheses hinv n A L hIdx8
  have hCoverCompat2 : CoordinateCoverStage.CoverMarkedAdmissibilityDescent hinv (fun d => d ≤ n) A :=
    cover_marked_admissibility_descent hinv (fun d => d ≤ n) A
  refine ⟨weighted_derivative_theory_holds.{u}.coefficient_ideal_properties, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro k instField W' W p g hg hsurj N μ Mem Z hZProp
    exact @SchemeGeometry.auxiliary_center_descends_open_cover (fun K inst => @SchemeGeometry.open_immersion_compat_axioms K inst)
      auxiliary_center_condition_of_local.{u} k instField W W' p g hg hsurj N μ Mem Z hZProp
  · intro T hV hP hO K hfK hFieldExt2 f E' hE hV' hP' hOrderBound11
    exact @cover_reindexed_field_base_change hinv n A L hIdx8 T hV hP hO K hfK hFieldExt2 f E'
      hE hV' hP' hOrderBound11
  · intro T hV hP hO K hfK hFieldExt2 f E' hE hV' hP' hTargetCondition
    exact @cover_sequence_field_base_change hinv n A L hIdx8 T hV hP hO K hfK hFieldExt2 f
      E' hE hV' hP'
  · intro T h hStage11 D i hi
    exact SchemeGeometry.CoordinateCoverStage.locally_open_immersion_cover_comp hinv A T h hStage11 D i hi
  · intro T h hStage11 hd
    exact SchemeGeometry.CoordinateCoverStage.locally_noetherian_cover_and_base hinv A hCoverCenter T h hStage11 hd
  · intro T h hStage11 hd
    have hWitness : T.Valid3 := h.valid
    have hcz : CharZero T.base := by
      cases hWitness
      assumption
    have hSmooth31 : AlgebraicGeometry.Smooth T.structureMap2 := by
      cases hWitness
      assumption
    have hLocallyFiniteType6 : AlgebraicGeometry.LocallyOfFiniteType T.structureMap2 := hWitness.locallyOfFiniteType
    have hsurj : AlgebraicGeometry.Surjective (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
      SchemeGeometry.CoordinateCoverStage.surjective_coefficient_cover_projection weighted_derivative_theory_holds.{u} T h
    have hOpenImmersion : SchemeGeometry.CoordinateCoverStage.IsLocallyOpenImmersion
        (SchemeGeometry.CoordinateCoverResolutionEquations.coefficientCoverProjection T hWitness) :=
      SchemeGeometry.CoefficientCoverGeometry.cover_projection_locally_open T hWitness
    have hMult : 1 ≤ SchemeGeometry.CoordinateCoverResolutionEquations.problemCoefficientWeight T := SchemeGeometry.one_le_coefficient_weight T.mult
    have hStageSpec2 := SchemeGeometry.CoordinateCoverStage.locally_noetherian_cover_and_base hinv A hCoverCenter T h hStage11 hd
    exact SchemeGeometry.coefficient_ideal_marked_admissible hinv (fun d => d ≤ n) A T h hOpenImmersion hMult hStage11 hd hStageSpec2.1 hStageSpec2.2
      (fun D i hi =>
        SchemeGeometry.CoordinateCoverStage.locally_open_immersion_cover_comp hinv A T h hStage11 D i hi)
  · intro T hV hStage11 I m hm
    exact marked_admissible_restore_units T hV hStage11 I m hm
  · intro T hV hO s i hi x
    exact SchemeGeometry.CoordinateCoverStage.resolution_order_le_mult hCoverCenter T hV hO s i hi x
  · intro T hV hP hO Y q g hCoverSmooth hq E' hE hV' hP' hOrderBound11
    exact @cover_reindexed_smooth_pullback hinv n A L hIdx8 hshift T hV hP hO Y q g hCoverSmooth
      hq E' hE hV' hP' hOrderBound11
  · intro T hV hP hO Y q g hCoverSmooth hG10 hq E' hE hV' hP' hOrderBound11
    have hpb := @cover_reindexed_smooth_pullback hinv n A L hIdx8 hshift T hV hP hO Y q g
      hCoverSmooth hq E' hE hV' hP' hOrderBound11
    refine @SchemeGeometry.isPullbackAfterOmittingEmptyCenters.is_sequence_pullback_of_surjective _ _ _ hG10 _ _ hpb ?_
    intro i hi
    by_cases hemp : SchemeGeometry.orderLocus T.ideal T.mult = ∅
    · exfalso
      have hlen : (SchemeGeometry.CoordinateCoverStage.coordinateCoverAlgorithm hinv A T).toBlowupSequence2.length = 0 :=
        SchemeGeometry.CoordinateCoverStage.cover_length_zero_of_empty_order_locus hinv (fun d => d ≤ n) A T hV hP hO
          hemp
      omega
    · have hNonzero : (SchemeGeometry.orderLocus T.ideal T.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hemp
      have hyp : SchemeGeometry.CoordinateCoverStage.StageHypotheses2 (fun d => d ≤ n) T := ⟨hP, hO, hNonzero, hV⟩
      obtain ⟨stageData, hStageSpec, heq⟩ :=
        SchemeGeometry.CoordinateCoverStage.exists_descended_algorithm_sequence hStageInvariant hCoverCompat2 remove_unit_boundary.{u}
          restore_unit_marked_admissibility.{u} T hyp
      rw [heq] at hi ⊢
      refine hStageSpec.centers_ne_top_of_pullback ?_ i hi
      intro l hl
      exact hStageInvariant.center_ne_top (SchemeGeometry.CoordinateCoverResolution.removeUnitBoundary T)
        (hyp.remove_unit_boundary remove_unit_boundary.{u}) l hl
  · intro T h
    exact SchemeGeometry.CoordinateCoverStage.flat_coefficient_cover_projection2 T h
  · intro T h
    exact SchemeGeometry.CoordinateCoverStage.surjective_coefficient_cover_projection weighted_derivative_theory_holds.{u} T h
  · intro T hV Y q e hClosedImm3 hq J hIndexJ ε hε
    exact @SchemeGeometry.CoordinateCoverStage.standard_and_dim_eq_on_ker_subscheme T hV Y q e hClosedImm3 hq J hIndexJ ε hε
  · intro T hWitness hm
    exact SchemeGeometry.CoordinateCoverStage.coefficient_ideal_eq_of_mult_one T hWitness hm
  · exact remove_unit_boundary.{u}
  · intro T hV hNonzero13 Y q e hClosedImm3 _hq hD
    exact @standard_with_single_cartier_boundary T hV Y e hClosedImm3 hD

theorem bounded_order_tower_compat_le (hinv : IsoTransportAxioms.{u}) (n : ℕ)
    (A : ℕ → ResolutionAlgorithm.{u}) (L L' : ResolutionAlgorithm.{u})
    (hCompat64 : TowerCompatibility (fun d => d < n) L L')
    (hIdx8 : ∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L)
    (hshift : BoundaryIndexShiftCompatibility (fun d => d ≤ n) A) :
    BoundedOrderTowerCompatibility (fun d => d ≤ n) (CoordinateCoverStage.coordinateCoverAlgorithm hinv A) L :=
  SchemeGeometry.CoordinateCoverStage.bounded_order_tower_compat_le hinv n A L L' hCompat64 hIdx8
    (stage_cover_center_hypotheses hinv n A L hIdx8)
    (cover_descent_hypotheses hinv n A L hIdx8 hshift)

theorem combine_bounded_order_tower_compat
    (hres : BlowupRestrictionProperty.{u}) :
    ∀ (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u}) (L L' : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L L' →
      (∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L) →
      BoundaryIndexShiftCompatibility (fun d => d ≤ n) A →
      BoundedOrderTowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).combineAlgorithm A) L := by
  intro n A L L' hCompat64 hIdx8 hshift
  have h : BoundedOrderTowerCompatibility (fun d => d ≤ n)
      (CoordinateCoverStage.coordinateCoverAlgorithm resolutionData_iso_invariant.{u} A) L :=
    bounded_order_tower_compat_le resolutionData_iso_invariant.{u} n A L L' hCompat64 hIdx8 hshift
  have heq : (resolutionComponents hres).combineAlgorithm A
      = CoordinateCoverStage.coordinateCoverAlgorithm resolutionData_iso_invariant.{u} A := by
    funext T
    rfl
  rw [heq]
  exact h

theorem resolution_bounded_order_tower_compat
    (hres : BlowupRestrictionProperty.{u}) :
    ∀ (n : ℕ) (A : ℕ → ResolutionAlgorithm.{u}) (L L' : ResolutionAlgorithm.{u}),
      TowerCompatibility (fun d => d < n) L L' →
      (∀ j : ℕ, BoundaryPrefixCompatibility (fun d => d ≤ n) j (A j) L) →
      BoundaryIndexShiftCompatibility (fun d => d ≤ n) A →
      BoundedOrderTowerCompatibility (fun d => d ≤ n) ((resolutionComponents hres).combineAlgorithm A) L :=
  combine_bounded_order_tower_compat hres
