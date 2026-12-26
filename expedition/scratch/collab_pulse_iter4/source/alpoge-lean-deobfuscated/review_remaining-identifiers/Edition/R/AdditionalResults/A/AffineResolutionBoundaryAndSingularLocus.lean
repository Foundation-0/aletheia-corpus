/- Reading edition
Combines boundary support calculations and stalk isomorphisms to relate the boundary on
dropped subschemes to the inverse image of the original nonsmooth locus under the stated
hypotheses.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.G.GenericPointsOfEmbeddedStrictTransforms
import R.AdditionalResults.W.WeightedDerivativeIdealFiltration
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.R.RecursiveResolutionByCoordinateCovers
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.A.AffineEmbeddingResolutionAssembly
import R.AdditionalResults.P.PrincipalizationSupportAndStrictTransforms
import R.AdditionalResults.S.StrictTransformGenericPointsAvoidCenters
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.E.EmbeddingTotalStageMaps
import R.AdditionalResults.G.GenericPointsAlongResolutionStages
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem comp_base_apply2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem stalk_map_iso_of_open_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  (S : AffineSpaceEmbedding k Y hDimY)

private theorem image_mem_kernel_support {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← comp_base_apply2, hfac]⟩

theorem mem_closure_center_of_kept (i : ℕ) (p : ↥(S.strictSubscheme i))
    (hp : p ∈ ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)))
    (hmem : (S.strictInclusion i).base p ∈ ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) :
    p ∈ (((S.closureCenterIdeal i).support : TopologicalSpace.Closeds ↥(S.strictSubscheme i)) :
      Set ↥(S.strictSubscheme i)) := by
  have hU : p ∈ S.keptOpen i := hp
  have htrace : p ∈ ((S.centerOnStrict i).support : Set ↥(S.strictSubscheme i)) := by
    rw [S.centerOnStrict_eq i]
    exact Scheme.IdealSheafData.mem_support_comap_iff.mpr hmem
  have hPtMem : (⟨p, hU⟩ : ↥(S.keptOpen i)) ∈
      ((((S.centerOnStrict i).comap (S.keptOpen i).ι).support :
        TopologicalSpace.Closeds ↥(S.keptOpen i).toScheme) :
        Set ↥(S.keptOpen i).toScheme) :=
    Scheme.IdealSheafData.mem_support_comap_iff.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at hPtMem
  obtain ⟨q, hq⟩ := hPtMem
  have hMemProp := image_mem_kernel_support
    (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫ (S.keptOpen i).ι) q
  rw [comp_base_apply2, hq] at hMemProp
  rw [S.closureCenterIdeal_eq i]
  exact hMemProp

private theorem strict_image_nonsmooth_aux
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hopen : ∀ j < S.length3, IsOpen (S.componentsInCenterUnion j))
    (hCentersSingular : S.centersInSingularLocus) :
    ∀ (i : ℕ), i ≤ S.length3 → ∀ p : ↥(S.strictSubscheme i),
      ¬ S.toEmbeddedData.AvoidsCenters i ((S.strictInclusion i).base p) →
      (S.strictCompose i ≫ S.strictZeroToY).base p ∈
        ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hNoetherianAll : ∀ m, m ≤ S.length3 → TopologicalSpace.NoetherianSpace ↥(S.stageScheme m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.toEmbeddedData.avoids_centers_zero _) hp
  | succ j ih =>
      intro hj p hp
      have hjLt : j < S.length3 := Nat.lt_of_succ_le hj
      have hjLe : j ≤ S.length3 := Nat.le_of_lt hjLt
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.stageScheme j) := hNoetherianAll j hjLe
      have hStrictNoetherian : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme j) :=
        S.noetherianSpace_strictSubscheme2 j
      have hNoethSuccJ : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (j + 1)) := hNoetherianAll (j + 1) hj
      have key : (S.strictInclusion j).base ((S.strictStep j).base p)
          = (S.stepMap3 j).base ((S.strictInclusion (j + 1)).base p) := by
        have h : (S.strictStep j ≫ S.strictInclusion j).base p
            = (S.strictInclusion (j + 1) ≫ S.stepMap3 j).base p := by
          rw [S.strictStep_comm j]
        simpa using h
      have hBaseEq : (S.strictCompose (j + 1) ≫ S.strictZeroToY).base p
          = (S.strictCompose j ≫ S.strictZeroToY).base ((S.strictStep j).base p) := by
        simp
      rw [hBaseEq]
      by_cases hc : (S.stepMap3 j).base ((S.strictInclusion (j + 1)).base p) ∈
          ((S.centerAt2 j).support : Set ↥(S.stageScheme j))
      · have hfc : (S.strictStep j).base p ∈
            ((S.keptOpen j : (S.strictSubscheme j).Opens) : Set ↥(S.strictSubscheme j)) :=
          S.strict_step_range_subset_kept_open j hjLt hStrictNoetherian hNoethSuccJ (hopen j hjLt) ⟨p, rfl⟩
        have hmem : (S.strictInclusion j).base ((S.strictStep j).base p) ∈
            ((S.centerAt2 j).support : Set ↥(S.stageScheme j)) := by
          rw [key]
          exact hc
        exact hCentersSingular j hjLt ((S.strictStep j).base p)
          (S.mem_closure_center_of_kept j ((S.strictStep j).base p)
            hfc hmem)
      · refine ih hjLe ((S.strictStep j).base p) ?_
        intro hClosed4
        have hEmbedded : S.toEmbeddedData.AvoidsCenters j ((S.stepMap3 j).base ((S.strictInclusion (j + 1)).base p)) := by
          rw [← key]
          exact hClosed4
        exact hp ((S.toEmbeddedData.avoids_centers_succ_iff j ((S.strictInclusion (j + 1)).base p)).mpr ⟨hc, hEmbedded⟩)

theorem strict_image_nonsmooth_of_not_clear [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hopen : ∀ j < S.length3, IsOpen (S.componentsInCenterUnion j))
    (hCentersSingular : S.centersInSingularLocus)
    (i : ℕ) (hi : i ≤ S.length3) (p : ↥(S.strictSubscheme i))
    (hp : ¬ S.toEmbeddedData.AvoidsCenters i ((S.strictInclusion i).base p)) :
    (S.strictCompose i ≫ S.strictZeroToY).base p ∈
      ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  strict_image_nonsmooth_aux S hN hopen hCentersSingular i hi p hp

private theorem mem_strict_transform_support_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (hDataZ : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((SchemeGeometry.strictTransformIdeal π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [SchemeGeometry.strict_support_eq_closure_preimage π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD hDataZ))

private theorem clear_of_avoids_boundary_aux
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) :
    ∀ (i : ℕ), i ≤ S.principalization2.length → ∀ x : ↥(S.principalization2.obj2 i),
      (∀ E ∈ S.principalization2.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.principalization2.obj2 i)) :
          Set ↥(S.principalization2.obj2 i))) →
      S.toEmbeddedData.AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.toEmbeddedData.avoids_centers_zero x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.principalization2.length := hi
      have hBoundaryStep := S.principalization2.boundary_succ i hilt
      have hCenterMem : S.principalization2.exceptionalIdeal2 i ∈ S.principalization2.boundary (i + 1) := by
        rw [hBoundaryStep]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.principalization2.stepMap2 i).base x) ∉
          (((S.principalization2.center i).support :
            TopologicalSpace.Closeds ↥(S.principalization2.obj2 i)) : Set ↥(S.principalization2.obj2 i)) := by
        intro hmem
        refine hx _ hCenterMem ?_
        rw [S.principalization2.exceptional_eq_comap i]
        exact Scheme.IdealSheafData.mem_support_comap_iff.mpr hmem
      refine (S.toEmbeddedData.avoids_centers_succ_iff i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.principalization2.stepMap2 i).base x) ?_
      intro E hE hmem
      have hLocNoetherian : AlgebraicGeometry.IsLocallyNoetherian (S.principalization2.obj2 (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (SchemeGeometry.strictTransformIdeal (S.principalization2.stepMap2 i) (S.principalization2.center i) E)
        ?_ ?_
      · rw [hBoundaryStep]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @mem_strict_transform_support_off_center (S.principalization2.obj2 i) (S.principalization2.obj2 (i + 1))
          (S.principalization2.stepMap2 i) hLocNoetherian (S.principalization2.center i) E x hmem hnc

theorem clear_of_avoids_boundary
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (i : ℕ) (hi : i ≤ S.length3) (x : ↥(S.stageScheme i))
    (hx : ∀ E ∈ S.boundary2 i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) :
      Set ↥(S.stageScheme i))) :
    S.toEmbeddedData.AvoidsCenters i x :=
  clear_of_avoids_boundary_aux S hN i hi x hx

private theorem ring_comp_is_iso {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (hWitness : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := hWitness
  infer_instance

private theorem is_iso_of_comp_is_iso_right {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hWitness : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := hWitness
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem stalk_map_iso_of_comp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact is_iso_of_comp_is_iso_right _ _ hf hfg

private theorem ideal_eq_of_comap_iso_eq {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem strict_transform_comap_off_center {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (SchemeGeometry.strictTransformIdeal π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [SchemeGeometry.strict_ideal_eq_restricted_comap_ker π Z D]
  exact SchemeGeometry.comap_ker_subscheme_open_immersion _ _

private theorem open_immersion_of_restricted_kernels {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (hKerEq14 : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have hClosedImm2 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have hKerOne := SchemeGeometry.comap_ker_eq_restrict_ker ι₁ (π ⁻¹ᵁ V)
  have hKerZero := SchemeGeometry.comap_ker_eq_restrict_ker ι₀ V
  have hcomp := SchemeGeometry.comap_ker_comp_open_immersion (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have hKerComp : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine ideal_eq_of_comap_iso_eq (π ∣_ V) _ _ ?_
    rw [hcomp, ← hKerOne, hKerEq14, hKerZero]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq hKerComp.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have hLiftIso : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac hKerComp
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem step_comp_structure_map (j : ℕ) :
    S.stepMap3 j ≫ S.levelStructureMap j = S.levelStructureMap (j + 1) := by
  have h := SchemeGeometry.BlowupSequence2.stage_map_succ S.blowupSequence j
  rw [AffineSpaceEmbedding.levelStructureMap_eq, AffineSpaceEmbedding.levelStructureMap_eq, h,
    CategoryTheory.Category.assoc]

private theorem strict_proj_comp_level_structure_map (i : ℕ) :
    S.strictCompose i ≫ S.strictInclusion 0 ≫ S.levelStructureMap 0 = S.strictInclusion i ≫ S.levelStructureMap i := by
  induction i with
  | zero => rw [AffineSpaceEmbedding.strictCompose_zero, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [AffineSpaceEmbedding.strictCompose_succ, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.strictStep_comm j, CategoryTheory.Category.assoc,
        step_comp_structure_map S j]

private theorem dropped_map_comp_structure_map (i : ℕ) :
    S.droppedToY i ≫ hDimY = S.droppedInclusion i ≫ S.strictInclusion i ≫ S.levelStructureMap i := by
  rw [AffineSpaceEmbedding.droppedToY_eq, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, AffineSpaceEmbedding.strictZeroToY_comp,
    ← strict_proj_comp_level_structure_map S i]

private theorem strict_to_zero_stalk_iso_of_clear
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) (j : ℕ) :
    j ≤ S.length3 → ∀ a : ↥(S.strictSubscheme j),
      S.toEmbeddedData.AvoidsCenters j ((S.strictInclusion j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.strictCompose j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [AffineSpaceEmbedding.strictCompose_zero]
      exact stalk_map_iso_of_open_immersion
        (CategoryTheory.CategoryStruct.id (S.strictSubscheme 0)) a
  | succ j ih =>
      intro hj a ha
      have hjLt : j < S.length3 := Nat.lt_of_succ_le hj
      have hNoetherianSucc : AlgebraicGeometry.IsNoetherian (S.stageScheme (j + 1)) := hN (j + 1) hj
      have hSpaceNoetherian : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (j + 1)) := inferInstance
      obtain ⟨hnc, hClosed4⟩ := (S.toEmbeddedData.avoids_centers_succ_iff j ((S.strictInclusion (j + 1)).base a)).mp ha
      have haMem : a ∈ (S.strictInclusion (j + 1) ⁻¹ᵁ
          (S.stepMap3 j ⁻¹ᵁ (S.centerAt2 j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.stepMap3 j ∣_ ((S.centerAt2 j).support.compl)) :=
        S.toEmbeddedData.is_iso_step_on_center_complement j hjLt
      have hKerEq14 : (AlgebraicGeometry.Scheme.Hom.ker (S.strictInclusion (j + 1))).comap
            (Scheme.Opens.ι (S.stepMap3 j ⁻¹ᵁ (S.centerAt2 j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.strictInclusion j)).comap
              (Scheme.Opens.ι ((S.centerAt2 j).support.compl))).comap
              (S.stepMap3 j ∣_ ((S.centerAt2 j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.strictIdeal_succ j]
        exact strict_transform_comap_off_center (S.stepMap3 j) (S.centerAt2 j) (S.strictIdeal j)
      have hOpenImm : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.strictInclusion (j + 1) ⁻¹ᵁ
            (S.stepMap3 j ⁻¹ᵁ (S.centerAt2 j).support.compl)) ≫ S.strictStep j) :=
        open_immersion_of_restricted_kernels (S.stepMap3 j) (S.strictInclusion j) (S.strictInclusion (j + 1))
          (S.strictStep j) ((S.centerAt2 j).support.compl) (S.strictStep_comm j) hKerEq14
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.strictStep j) a) :=
        stalk_map_iso_of_comp
          (Scheme.Opens.ι (S.strictInclusion (j + 1) ⁻¹ᵁ
            (S.stepMap3 j ⁻¹ᵁ (S.centerAt2 j).support.compl))) (S.strictStep j)
          ⟨a, haMem⟩ (stalk_map_iso_of_open_immersion _ _) (stalk_map_iso_of_open_immersion _ _)
      have hb : (S.strictInclusion j).base ((S.strictStep j).base a)
          = (S.stepMap3 j).base ((S.strictInclusion (j + 1)).base a) := by
        have h := congrArg (fun f : S.strictSubscheme (j + 1) ⟶ S.stageScheme j => f.base a)
          (S.strictStep_comm j)
        simpa using h
      have hPropImage : S.toEmbeddedData.AvoidsCenters j ((S.strictInclusion j).base ((S.strictStep j).base a)) := by
        rw [hb]
        exact hClosed4
      have hIh := ih (Nat.le_of_succ_le hj) ((S.strictStep j).base a) hPropImage
      rw [AffineSpaceEmbedding.strictCompose_succ, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact ring_comp_is_iso _ _ hIh h2

private theorem formally_smooth_of_ring_iso {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem formally_smooth_of_comp_iso {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (formally_smooth_of_ring_iso (CategoryTheory.inv ψ))

theorem dropped_image_smooth_of_clear [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hopen : ∀ j < S.length3, IsOpen (S.componentsInCenterUnion j))
    (hsmooth : S.DroppedSmooth)
    (i : ℕ) (hi : i < S.length3) (q : ↥(S.droppedSubscheme i))
    (hq : S.toEmbeddedData.AvoidsCenters i ((S.strictInclusion i).base ((S.droppedInclusion i).base q))) :
    (S.droppedToY i).base q ∉
      ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have hStrictReduced : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
    S.isReduced_strictSubscheme hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.stageScheme i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
    S.noetherianSpace_strictSubscheme2 i
  obtain ⟨e, he⟩ := S.dropped_subscheme_iso_center_open i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.droppedInclusion i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.strictZeroToY :=
    SchemeGeometry.isOpenImmersion_initial_subscheme S
  have hchain := strict_to_zero_stalk_iso_of_clear S hN i (le_of_lt hi) ((S.droppedInclusion i).base q) hq
  have hSmooth31 : AlgebraicGeometry.Smooth (S.droppedToY i ≫ hDimY) := by
    rw [dropped_map_comp_structure_map S i]
    exact hsmooth i hi
  have hStalkIso : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.droppedToY i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.strictZeroToY
        ((S.strictCompose i).base ((S.droppedInclusion i).base q))) := stalk_map_iso_of_open_immersion _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.droppedInclusion i) q) :=
      stalk_map_iso_of_open_immersion _ _
    rw [AffineSpaceEmbedding.droppedToY_eq, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact ring_comp_is_iso _ _ (ring_comp_is_iso _ _ h1 hchain) h2
  have htop : (S.droppedToY i ≫ hDimY).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr hSmooth31
  have hqSmooth : q ∈ (S.droppedToY i ≫ hDimY).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have hSmoothData := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp hqSmooth
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hSmoothData
  have hStalkHom : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap hDimY
      ((S.droppedToY i).base q))).FormallySmooth :=
    formally_smooth_of_comp_iso _ _ hSmoothData
  have hBaseSmooth : (S.droppedToY i).base q ∈ hDimY.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr hStalkHom
  exact hmem hBaseSmooth

theorem dropped_image_smooth_off_boundary [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (hopen : ∀ j < S.length3, IsOpen (S.componentsInCenterUnion j))
    (hsmooth : S.DroppedSmooth)
    (i : ℕ) (hi : i < S.length3) (q : ↥(S.droppedSubscheme i))
    (hq : ∀ E ∈ S.boundary2 i,
      (S.strictInclusion i).base ((S.droppedInclusion i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.stageScheme i)) : Set ↥(S.stageScheme i))) :
    (S.droppedToY i).base q ∉
      ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have hTypeProp : S.toEmbeddedData.AvoidsCenters i ((S.strictInclusion i).base ((S.droppedInclusion i).base q)) :=
    clear_of_avoids_boundary S hN i (le_of_lt hi)
      ((S.strictInclusion i).base ((S.droppedInclusion i).base q)) hq
  exact dropped_image_smooth_of_clear S hN hopen hsmooth i hi q hTypeProp

end AffineSpaceEmbedding

private theorem not_clear_of_mem_boundary_aux {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : AffineSpaceEmbedding k Y hDimY) :
    ∀ (i : ℕ), i ≤ S.principalization2.length →
      ∀ E : (S.principalization2.obj2 i).IdealSheafData, E ∈ S.principalization2.boundary i →
        ∀ x : ↥(S.principalization2.obj2 i), x ∈ (E.support : Set ↥(S.principalization2.obj2 i)) →
          ¬ S.toEmbeddedData.AvoidsCenters i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.principalization2.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx hClosed4
      have hilt : i < S.principalization2.length := hi
      rw [S.principalization2.boundary_succ i hilt, List.mem_append] at hE
      have hEmbedded := (S.toEmbeddedData.avoids_centers_succ_iff i x).mp hClosed4
      rcases hE with hE | hE
      · obtain ⟨E', hEMem, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.principalization2.stepMap2 i)).support :
            Set ↥(S.principalization2.obj2 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (SchemeGeometry.comap_le_strict_transform_ideal (S.principalization2.stepMap2 i)
              (S.principalization2.center i) E') hx
        have hMembership2 : (S.principalization2.stepMap2 i).base x ∈
            (E'.support : Set ↥(S.principalization2.obj2 i)) :=
          IdentityPullback.map_mem_support_of_mem_comap (S.principalization2.stepMap2 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' hEMem _ hMembership2 hEmbedded.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.principalization2.exceptional_eq_comap i] at hx
        have hMembership2 : (S.principalization2.stepMap2 i).base x ∈
            ((S.principalization2.center i).support : Set ↥(S.principalization2.obj2 i)) :=
          IdentityPullback.map_mem_support_of_mem_comap (S.principalization2.stepMap2 i)
            (S.principalization2.center i) x hx
        exact hEmbedded.1 hMembership2

theorem not_clear_of_mem_boundary (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    (i : ℕ) (hi : i ≤ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3)
    (E : ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i).IdealSheafData)
    (hE : E ∈ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).boundary2 i)
    (x : ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) :
      Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i))) :
    ¬ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).toEmbeddedData.AvoidsCenters i x :=
  not_clear_of_mem_boundary_aux (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) i hi E hE
    x hx

theorem boundary_subset_preimage_nonsmooth (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (hopen : ∀ j < (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3,
      IsOpen ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenterUnion j))
    (hCentersSingular : (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).centersInSingularLocus)
    (i : ℕ) (hi : i < (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3) :
    ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i ≫
          (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base ⁻¹'
        (⋃ E ∈ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).boundary2 i,
          ((E.support : TopologicalSpace.Closeds
              ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) :
            Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i))) ⊆
      ⇑((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedToY i).base ⁻¹'
        ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i ≫
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base q ∈
      ⋃ E ∈ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).boundary2 i,
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) :
          Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i ≫
        (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base q
      = ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base
          (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base q) :=
    comp_base_apply2 _ _ q
  rw [hbase] at hmem
  have hnc := not_clear_of_mem_boundary A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY i (le_of_lt hi) E hE
    (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base
      (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base q)) hmem
  have hResult := (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strict_image_nonsmooth_of_not_clear
    (embedding_ambient_levels_noetherian A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) hopen hCentersSingular i (le_of_lt hi)
    (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base q) hnc
  show ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedToY i).base q ∈
    ((nonSmoothLocus hDimY : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [AffineSpaceEmbedding.droppedToY_eq, comp_base_apply2]
  exact hResult

theorem dropped_boundary_eq_nonsmooth_preimage (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    (hopen : ∀ j < (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3,
      IsOpen ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenterUnion j))
    (hsmooth : (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedSmooth)
    (hCentersSingular : (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).centersInSingularLocus) :
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).DroppedSingularEqBoundary := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (boundary_subset_preimage_nonsmooth A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY hopen hCentersSingular i hi)
  intro q hq
  by_contra hcon
  have hBoundaryAll : ∀ E ∈ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).boundary2 i,
      ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i).base
          (((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) :
          Set ↥((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := comp_base_apply2
      ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).droppedInclusion i)
      ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).strictInclusion i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y
      hDimY).dropped_image_smooth_off_boundary
    (embedding_ambient_levels_noetherian A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) hopen hsmooth i hi q hBoundaryAll hq

theorem affine_boundary_of_embedding_facts (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u}) (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u})
    (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hiso : AffineComponentsInCenterOpen A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hsmooth : AlgDroppedSmooth A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hEmbeddingData : affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hCentersSingular : AlgInducedSingularCompatible A hClosedEmbed hNormalCrossings2 hSmooth31 hEmbeddingData) :
    AlgDroppedSingularEqBoundary A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  refine dropped_boundary_eq_nonsmooth_preimage A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY (hiso k Y hDimY)
    (hsmooth k Y hDimY) ?_
  exact AffineSpaceEmbedding.centers_in_singular_locus_of_compat
    (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY) (hEmbeddingData k Y hDimY) (hCentersSingular k Y hDimY)

end SchemeGeometry

end
