/- Reading edition
Under cover center hypotheses and bounded order, proves that transformed hypersurfaces
remain adapted and retain simple normal crossings with newly added boundary divisors given
initial crossings.
-/

import Mathlib
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.C.CoordinateBlowupChartAlgebra
import R.AdditionalResults.N.NormalCrossingsAcrossBlowups
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.SmoothPullbackOfDerivativeIdealSheaves
import R.AdditionalResults.A.AdaptedHypersurfacesAndOrderLoci
import R.AdditionalResults.I.IdealPowerBoundsAndProductContainment
import R.AdditionalResults.A.AdaptedCoordinatesFromOrder
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.M.MarkedBlowupBoundaryPropagation
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.C.CoverCenterGeometryConsequences
import R.AdditionalResults.E.ExplicitBlowupSequenceConversions
import R.AdditionalResults.C.ComponentAvoidanceInMarkedBlowups
import R.AdditionalResults.R.ResolutionDataUnderSchemeIsomorphisms
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.M.MarkedBlowupSupportContainment
import R.AdditionalResults.S.StandardResolutionProblemsAtEachStage
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

theorem adapted_hypersurface_congr (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : IsAdaptedHypersurface k p A μ H) :
    IsAdaptedHypersurface k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem locally_of_finite_type_of_smooth {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem adapted_congr_explicit_instances (k : Type u) [instField9 : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (one_le_I_two : AlgebraicGeometry.LocallyOfFiniteType p)
    (alpha_add_three_le_two_pow_I_two : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @IsAdaptedHypersurface k instField9 P p one_le_I_two A μ H) :
    @IsAdaptedHypersurface k instField9 P p' alpha_add_three_le_two_pow_I_two A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem adapted_hypersurface_comap_iso (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : IsAdaptedHypersurface k q A m H) :
    IsAdaptedHypersurface k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : penultimateIdeal k (e.hom ≫ q) (A.comap e.hom) m
      = (penultimateIdeal k q A m).comap e.hom := by
    rw [penultimateIdeal_eq_iterate, penultimateIdeal_eq_iterate]
    exact iterated_deriv_ideal_sheaf_smooth_comap k q e.hom (m - 1) A
  rw [is_adapted_hypersurface_iff] at h
  rw [is_adapted_hypersurface_iff]
  intro x
  obtain ⟨U, hU, hxU, hUProp⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases hUProp with ⟨hdisj, htop⟩ | ⟨n, c, j, hLocalEq8, hPenultEq⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' orderLocus A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [orderLocus_comap_iso]
      exact hd
    · rw [restrictIdeal_comap, htop]
      simp
  · right
    refine ⟨n, EtaleCoordinateChart.transport q e c, j, ?_, ?_⟩
    · rw [restrictIdeal_comap, hLocalEq8, EtaleCoordinateChart.transported_chart_coordIdeal]
    · rw [is_adapted_coordinate_iff] at hPenultEq
      rw [is_adapted_coordinate_iff, EtaleCoordinateChart.transported_chart_coordIdeal, hmax, restrictIdeal_comap]
      exact Scheme.IdealSheafData.comap_mono _ hPenultEq

theorem adapted_hypersurface_transformAt (hCoverCenter : CoverCenterHypotheses.{u})
    (S : ResolutionProblem.{u}) (hWitness : S.Valid3)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @IsAdaptedHypersurface S.base _ S.scheme S.structureMap2 hWitness.locallyOfFiniteType
      S.ideal S.mult H)
    (u : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.structureMap2)] :
    IsAdaptedHypersurface S.base (u.proj t ≫ S.structureMap2) (u.ideal t) S.mult
      (CoordinateCoverResolution.transformAt u H t) := by
  have hLocFiniteType : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structureMap2) := by
    intro i hi
    have hSmooth31 : AlgebraicGeometry.Smooth (u.toPrincipalization2.stageStructureMap i) :=
      MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hWitness u.toPrincipalization2 i
        (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hi)
    rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap] at hSmooth31
    exact locally_of_finite_type_of_smooth hSmooth31
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structureMap2),
        @IsAdaptedHypersurface S.base _ _ (u.proj i ≫ S.structureMap2) inst
          (u.ideal i) S.mult (CoordinateCoverResolution.transformAt u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.structureMap2) := by
          rw [← u.proj_zero]
          exact inst
        refine adapted_congr_explicit_instances S.base hiso inst ?_ (u.boundary5).symm
          (CoordinateCoverResolution.transformAt_zero u H).symm
          (@adapted_hypersurface_comap_iso S.base _ _ _ S.structureMap2 hWitness.smooth
            hWitness.locallyOfFiniteType u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have hProjJFiniteType : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structureMap2) :=
          hLocFiniteType j (le_of_lt hjl)
        have hStepJFiniteType : AlgebraicGeometry.LocallyOfFiniteType (u.toPrincipalization2.stageStructureMap j) := by
          rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap]
          exact hProjJFiniteType
        have hCompLocallyFiniteType : AlgebraicGeometry.LocallyOfFiniteType
            (u.toPrincipalization2.stageStructureMap (j + 1)) := by
          rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap]
          exact inst
        have hlt : j < u.toPrincipalization2.toBlowupSequence2.length := by
          rw [MarkedBlowupSequenceData.toPrincipalization_length]
          exact hjl
        have hadm := adapted_congr_explicit_instances S.base hProjJFiniteType hStepJFiniteType
          (MarkedBlowupSequenceData.toPrincipalization_stageStructureMap u j).symm
          (MarkedBlowupSequenceData.toPrincipalization_ideal u j).symm
          (rfl : CoordinateCoverResolution.transformAt u H j = CoordinateCoverResolution.transformAt u H j)
          (ih (le_of_lt hjl) hProjJFiniteType)
        have hPrincSpec := @CoverCenterHypotheses.adapted_hypersurface_strict_transform hCoverCenter S hWitness hSplit23 u.toPrincipalization2
          j hlt hStepJFiniteType hCompLocallyFiniteType (CoordinateCoverResolution.transformAt u H j) hadm
        have hStrictEq : strictTransformIdeal (u.toPrincipalization2.stepMap2 j) (u.toPrincipalization2.center j)
            (CoordinateCoverResolution.transformAt u H j) = CoordinateCoverResolution.transformAt u H (j + 1) := by
          simp only [MarkedBlowupSequenceData.toPrincipalization_stepMap, MarkedBlowupSequenceData.toPrincipalization_center,
            CoordinateCoverResolution.transformAt_succ]
          rfl
        exact adapted_congr_explicit_instances S.base hCompLocallyFiniteType inst
          (MarkedBlowupSequenceData.toPrincipalization_stageStructureMap u (j + 1))
          (MarkedBlowupSequenceData.toPrincipalization_ideal u (j + 1)) hStrictEq hPrincSpec
  exact key t ht (hLocFiniteType t ht)

private theorem radical_le_of_reduced_subscheme {X : Scheme.{u}} (I : X.IdealSheafData)
    (hReduced24 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := hReduced24
  have hKerSubscheme : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq hKerSubscheme.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq hKerSubscheme)

theorem snc_transform_with_new_boundary (hCoverCenter : CoverCenterHypotheses.{u})
    (S : ResolutionProblem.{u}) (hWitness : S.Valid3)
    (hSplit23 : ∀ x : ↥S.scheme, orderAt S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @IsAdaptedHypersurface S.base _ S.scheme S.structureMap2 hWitness.locallyOfFiniteType
      S.ideal S.mult H)
    (u : MarkedBlowupSequenceData S.structureMap2 S.ideal S.mult S.boundary)
    (h0 : IsSimpleNormalCrossings (u.proj 0 ≫ S.structureMap2) [CoordinateCoverResolution.transformAt u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    IsSimpleNormalCrossings (u.proj t ≫ S.structureMap2)
      (CoordinateCoverResolution.transformAt u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.structureMap2) := by
    intro i hi
    have hSmooth31 : AlgebraicGeometry.Smooth (u.toPrincipalization2.stageStructureMap i) :=
      MarkedBlowupSequence.smooth_stageStructureMap divisor_support_avoids_components hWitness u.toPrincipalization2 i
        (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hi)
    rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap] at hSmooth31
    exact hSmooth31
  have hTransformLe : ∀ i : ℕ, i < u.length →
      CoordinateCoverResolution.transformAt u H i ≤ u.center i := by
    intro i hi
    have hProjSmooth2 : AlgebraicGeometry.Smooth (u.proj i ≫ S.structureMap2) := hsmooth i (le_of_lt hi)
    have hProjIFiniteType : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.structureMap2) :=
      locally_of_finite_type_of_smooth hProjSmooth2
    have hcz : CharZero S.base := hWitness.charZero
    have hadm := adapted_hypersurface_transformAt hCoverCenter S hWitness hSplit23 H hH u i (le_of_lt hi)
    have hcos := hadm.order_locus_subset_support hWitness.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((CoordinateCoverResolution.transformAt u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.stepValid i hi) hcos
    have hSupportLe : (u.center i).support ≤ (CoordinateCoverResolution.transformAt u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : CoordinateCoverResolution.transformAt u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp hSupportLe
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have hCenterSmooth : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.structureMap2)) := u.smooth_component_union_center i hi
    have hReduced24 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      reduced_of_smooth_over_field ((u.center i).subschemeι ≫ (u.proj i ≫ S.structureMap2))
    exact le_trans h1 (radical_le_of_reduced_subscheme (u.center i) hReduced24)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have hjLe : j ≤ u.length := le_of_lt hjl
      have hProjSmooth : AlgebraicGeometry.Smooth (u.proj j ≫ S.structureMap2) := hsmooth j hjLe
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.structureMap2) :=
        locally_of_finite_type_of_smooth hProjSmooth
      have hNoetherian : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        MarkedBlowupSequence.isNoetherian_modelOver divisor_support_avoids_components hWitness u.toPrincipalization2 (j + 1)
          (by rw [MarkedBlowupSequenceData.toPrincipalization_length]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have hBoundaryIH : IsSimpleNormalCrossings (u.proj j ≫ S.structureMap2)
          (CoordinateCoverResolution.transformAt u H j :: (u.boundary j).drop S.boundary.length) := ih hjLe
      have hNormalCrossings : CenterHasNormalCrossings (u.proj j ≫ S.structureMap2) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have hBoundarySpec2 := u.component_union_has_normal_crossings j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at hBoundarySpec2
        exact CenterHasNormalCrossings.of_append_right hBoundarySpec2
      have hcons : CenterHasNormalCrossings (u.proj j ≫ S.structureMap2) (u.center j)
          (CoordinateCoverResolution.transformAt u H j :: (u.boundary j).drop S.boundary.length) := by
        have hStageSmooth : AlgebraicGeometry.Smooth (u.toPrincipalization2.stageStructureMap j) := by
          rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap]
          exact hProjSmooth
        have hlt : j < u.toPrincipalization2.toBlowupSequence2.length := by
          rw [MarkedBlowupSequenceData.toPrincipalization_length]
          exact hjl
        have hTransformProp : IsSimpleNormalCrossings (u.toPrincipalization2.stageStructureMap j)
            (CoordinateCoverResolution.transformAt u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap]
          exact hBoundaryIH
        have hCenterCompat : CenterHasNormalCrossings (u.toPrincipalization2.stageStructureMap j) (u.toPrincipalization2.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap, MarkedBlowupSequenceData.toPrincipalization_center]
          exact hNormalCrossings
        have hTransformLeCenter : CoordinateCoverResolution.transformAt u H j ≤ u.toPrincipalization2.center j := by
          rw [MarkedBlowupSequenceData.toPrincipalization_center]
          exact hTransformLe j hjl
        have hres := @CoverCenterHypotheses.center_normal_crossings_cons hCoverCenter S u.toPrincipalization2 j hlt hStageSmooth
          (CoordinateCoverResolution.transformAt u H j) ((u.boundary j).drop S.boundary.length)
          hTransformProp hCenterCompat hTransformLeCenter
        rw [MarkedBlowupSequenceData.toPrincipalization_stageStructureMap, MarkedBlowupSequenceData.toPrincipalization_center] at hres
        exact hres
      have hDropMap : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (strictTransformIdeal (u.map j) (u.center j)) ++
            [exceptionalIdeal (u.map j) (u.center j)] :=
        u.boundary_succ_drop hjl S.boundary.length
          (by rw [u.boundary_length j hjLe]; omega)
      rw [hDropMap, CoordinateCoverResolution.transformAt_succ, u.proj_succ j, Category.assoc]
      exact simple_normal_crossings_blowup_cons (u.proj j ≫ S.structureMap2) (u.map j)
        (u.center j) (CoordinateCoverResolution.transformAt u H j)
        ((u.boundary j).drop S.boundary.length) (u.stepSpec j hjl) hBoundaryIH hcons

end SchemeGeometry

end
