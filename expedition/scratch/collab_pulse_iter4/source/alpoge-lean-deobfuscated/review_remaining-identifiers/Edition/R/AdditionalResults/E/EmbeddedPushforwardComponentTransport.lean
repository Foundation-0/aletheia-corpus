/- Reading edition
Shows that strict subscheme isomorphisms transport components contained in centers,
dropped closed subsets, kept opens and center ideals, and identifies dropped subschemes
under reducedness.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.E.EmbeddedSequenceCenterBaseChange
import R.AdditionalResults.D.DroppedSubschemesUnderEmbeddedBaseChange
import R.AdditionalResults.E.EmbeddedSequencePushforwardIsomorphisms
import R.AdditionalResults.F.FlatPullbackOfComponentVanishingIdeals
import R.AdditionalResults.F.FlatBaseChangeAndIdealSheafDescent
import R.AdditionalResults.N.NoetherianComponentsAndSchemeInstances
import R.AdditionalResults.S.StrictTransformClosedImmersionPushforward
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequencePushforward

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  {S S' : EmbeddedSequenceData k Y hDimY}

private theorem mem_components_iff_image_mem {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have hImageIrred : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have hImageIrredG : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have hImageImage : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro hCNonneg
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := hCNonneg
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨hImageIrred C hC.1, ?_⟩
    intro t ht hsub
    have hImageSub6 : f '' C ⊆ t := hsub
    have hCSub : C ⊆ g '' t := fun x hx => ⟨f x, hImageSub6 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (hImageIrredG t ht) hCSub
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro hCNonneg
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := hCNonneg
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := hImageIrredG _ hC.1
      rwa [hImageImage] at h1
    · intro t ht hsub
      have hImageSub6 : C ⊆ t := hsub
      have hImageSub : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hImageSub6 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (hImageIrred t ht) hImageSub
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have hxEq : x' = x := hinj hxx
      rwa [← hxEq]

theorem mem_componentsInCenter_iff_image (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3)
    (C : Set ↥(S.strictSubscheme i)) :
    C ∈ S.componentsInCenter i ↔
      ⇑((P.strictSubschemeIso i hi.le).hom) '' C ∈ S'.componentsInCenter i := by
  have hgf : ∀ x : ↥(S.strictSubscheme i),
      ((P.strictSubschemeIso i hi.le).inv).base (((P.strictSubschemeIso i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.strictSubschemeIso i hi.le) x
  have hfg : ∀ y : ↥(S'.strictSubscheme i),
      ((P.strictSubschemeIso i hi.le).hom).base (((P.strictSubschemeIso i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.strictSubschemeIso i hi.le) y
  have hcomm : ∀ x : ↥(S.strictSubscheme i),
      (S'.strictInclusion i).base (((P.strictSubschemeIso i hi.le).hom).base x)
        = (P.stageMap i hi.le).base ((S.strictInclusion i).base x) := fun x =>
    congrArg (fun g : S.strictSubscheme i ⟶ S'.stageScheme i => g.base x)
      (P.strict_iso_hom_comp_inclusion i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.stageMap i hi.le)).injective
  have hsupp := P.center_support_eq_image i hi
  simp only [EmbeddedSequenceData.mem_componentsInCenter]
  refine and_congr (mem_components_iff_image_mem (⇑((P.strictSubschemeIso i hi.le).hom))
    (⇑((P.strictSubschemeIso i hi.le).inv)) (P.strictSubschemeIso i hi.le).hom.base.hom.continuous
    (P.strictSubschemeIso i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.strictInclusion i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.strictInclusion i).base (((P.strictSubschemeIso i hi.le).hom).base x)
        ∈ ((S'.centerAt2 i).support : Set ↥(S'.stageScheme i)) :=
      h ⟨((P.strictSubschemeIso i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, hwEq⟩ := hmem
    have hBaseEq4 : (P.stageMap i hi.le).base w
        = (P.stageMap i hi.le).base ((S.strictInclusion i).base x) := hwEq.trans (hcomm x)
    have hwx : w = (S.strictInclusion i).base x := hinj hBaseEq4
    rwa [hwx] at hw

private theorem sUnion_eq_image_of_surjective {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, hyC⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, hyC, rfl⟩⟩

theorem componentsInCenterUnion_eq_image (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    S'.componentsInCenterUnion i = ⇑((P.strictSubschemeIso i hi.le).hom) '' S.componentsInCenterUnion i := by
  have hsurj : Function.Surjective ⇑((P.strictSubschemeIso i hi.le).hom) :=
    (Scheme.homeoOfIso (P.strictSubschemeIso i hi.le)).surjective
  rw [S'.componentsInCenterUnion_eq i, S.componentsInCenterUnion_eq i]
  exact sUnion_eq_image_of_surjective _ hsurj _ _
    (fun C => P.mem_componentsInCenter_iff_image i hi C)

private theorem iso_image_eq_inv_preimage {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem center_union_eq_inv_preimage (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    S'.componentsInCenterUnion i = ⇑((P.strictSubschemeIso i hi.le).inv) ⁻¹' S.componentsInCenterUnion i :=
  (P.componentsInCenterUnion_eq_image i hi).trans
    (iso_image_eq_inv_preimage (P.strictSubschemeIso i hi.le) (S.componentsInCenterUnion i))

theorem preimage_componentsInCenterUnion (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    ⇑((P.strictSubschemeIso i hi.le).hom) ⁻¹' S'.componentsInCenterUnion i = S.componentsInCenterUnion i := by
  rw [P.componentsInCenterUnion_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.strictSubschemeIso i hi.le)).injective

theorem droppedClosed_eq_image (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) =
      ⇑((P.strictSubschemeIso i hi.le).hom) '' (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) := by
  have h1 : (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) = closure (S'.componentsInCenterUnion i) := rfl
  have h2 : (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) = closure (S.componentsInCenterUnion i) := rfl
  rw [h1, h2, P.componentsInCenterUnion_eq_image i hi]
  exact ((Scheme.homeoOfIso (P.strictSubschemeIso i hi.le)).image_closure (S.componentsInCenterUnion i)).symm

theorem preimage_droppedClosed (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    ⇑((P.strictSubschemeIso i hi.le).hom) ⁻¹' (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) =
      (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) := by
  rw [P.droppedClosed_eq_image i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.strictSubschemeIso i hi.le)).injective

theorem comap_droppedIdeal (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.length3) :
    (S'.droppedIdeal i).comap (P.strictSubschemeIso i hi.le).hom = S.droppedIdeal i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.strictSubscheme i) :=
    S'.strict_subscheme_noetherian_space3 i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
    S.strict_subscheme_noetherian_space3 i (P.le_source_length_of_le_target_length hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.strictSubscheme i) :=
    S'.strict_subscheme_reduced i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
    S.strict_subscheme_reduced i (P.le_source_length_of_le_target_length hi.le)
  have hfl : AlgebraicGeometry.Flat (P.strictSubschemeIso i hi.le).hom := inferInstance
  have hS : S'.componentsInCenter i ⊆ irreducibleComponents ↥(S'.strictSubscheme i) :=
    fun C hC => ((S'.mem_componentsInCenter i C).mp hC).1
  have hUnionEq : (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) = ⋃₀ (S'.componentsInCenter i) :=
    (S'.droppedClosed_eq_union i).trans (S'.componentsInCenterUnion_eq i)
  have hZ' : (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) =
      ⇑((P.strictSubschemeIso i hi.le).hom).base ⁻¹' (⋃₀ (S'.componentsInCenter i)) := by
    rw [← hUnionEq]
    exact (P.preimage_droppedClosed i hi).symm
  rw [S'.droppedIdeal_eq i, S.droppedIdeal_eq i]
  exact comap_vanishing_ideal_components (P.strictSubschemeIso i hi.le).hom hS hUnionEq hZ'

private theorem exists_subscheme_iso_of_comap_eq {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem exists_dropped_subscheme_iso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.length3) :
    ∃ e : S.droppedSubscheme i ≅ S'.droppedSubscheme i,
      e.hom ≫ S'.droppedInclusion i = S.droppedInclusion i ≫ (P.strictSubschemeIso i hi.le).hom := by
  exact exists_subscheme_iso_of_comap_eq (P.strictSubschemeIso i hi.le) (S.droppedIdeal i)
    (S'.droppedIdeal i) (P.comap_droppedIdeal i hi)

def droppedSubschemeIso (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.length3) : S.droppedSubscheme i ≅ S'.droppedSubscheme i :=
  (P.exists_dropped_subscheme_iso i hi).choose

@[reassoc]
theorem droppedSubschemeIso_hom_inclusion (P : EmbeddedSequencePushforward S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.length3) :
    (P.droppedSubschemeIso i hi).hom ≫ S'.droppedInclusion i = S.droppedInclusion i ≫ (P.strictSubschemeIso i hi.le).hom :=
  (P.exists_dropped_subscheme_iso i hi).choose_spec

theorem preimage_keptOpen (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (P.strictSubschemeIso i hi.le).hom ⁻¹ᵁ (S'.keptOpen i) = S.keptOpen i := by
  have h : ⇑((P.strictSubschemeIso i hi.le).hom) ⁻¹' (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) =
      (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) := P.preimage_droppedClosed i hi
  have h2 : ⇑((P.strictSubschemeIso i hi.le).hom) ⁻¹'
      ((↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i))ᶜ) =
      ((↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem keptOpen_eq_image (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (↑(S'.keptOpen i) : Set ↥(S'.strictSubscheme i)) =
      ⇑((P.strictSubschemeIso i hi.le).hom) '' (↑(S.keptOpen i) : Set ↥(S.strictSubscheme i)) := by
  have key : (↑(S'.droppedClosed i) : Set ↥(S'.strictSubscheme i)) =
      ⇑((P.strictSubschemeIso i hi.le).inv) ⁻¹' (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)) :=
    (P.droppedClosed_eq_image i hi).trans
      (iso_image_eq_inv_preimage (P.strictSubschemeIso i hi.le)
        (↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i)))
  rw [S'.coe_keptOpen i, S.coe_keptOpen i, key,
    iso_image_eq_inv_preimage (P.strictSubschemeIso i hi.le)
      ((↑(S.droppedClosed i) : Set ↥(S.strictSubscheme i))ᶜ),
    Set.preimage_compl]

theorem comap_centerOnStrict (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (S'.centerOnStrict i).comap (P.strictSubschemeIso i hi.le).hom = S.centerOnStrict i := by
  have hMapEq : S'.centerAt2 i = (S.centerAt2 i).map (P.stageMap i hi.le) := by
    rw [P.componentEq i hi, map_eq_pushforwardIdeal]
  simp only [EmbeddedSequenceData.centerOnStrict_eq]
  rw [← Scheme.IdealSheafData.comap_comp, P.strict_iso_hom_comp_inclusion i hi.le,
    Scheme.IdealSheafData.comap_comp, hMapEq, comap_map_of_closed_immersion]

private theorem exists_open_iso_of_preimage_eq2 {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have hForward : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have hBackward : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact hForward _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine hBackward _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem comap_closureCenterIdeal (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (S'.closureCenterIdeal i).comap (P.strictSubschemeIso i hi.le).hom = S.closureCenterIdeal i := by
  have hNoetherian : TopologicalSpace.NoetherianSpace ↥(S'.strictSubscheme i) :=
    S'.strict_subscheme_noetherian_space3 i hi.le
  have hNoetherianOpen : TopologicalSpace.NoetherianSpace ↥((S'.keptOpen i).toScheme) :=
    noetherian_space_open_subscheme (S'.strictSubscheme i) (S'.keptOpen i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.keptOpen i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.strictSubschemeIso i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, hPsiSpec⟩ := exists_open_iso_of_preimage_eq2 (P.strictSubschemeIso i hi.le) (S.keptOpen i)
    (S'.keptOpen i) (P.preimage_keptOpen i hi)
  have := hψ
  have H : IsPullback ψ (S.keptOpen i).ι (S'.keptOpen i).ι (P.strictSubschemeIso i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨hPsiSpec⟩
  have key := comap_map_of_flat_pullback H
    ((S'.centerOnStrict i).comap (S'.keptOpen i).ι)
  have hW : ((S'.centerOnStrict i).comap (S'.keptOpen i).ι).comap ψ
      = (S.centerOnStrict i).comap (S.keptOpen i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hPsiSpec, Scheme.IdealSheafData.comap_comp,
      P.comap_centerOnStrict i hi]
  rw [hW] at key
  have hS' : S'.closureCenterIdeal i
      = ((S'.centerOnStrict i).comap (S'.keptOpen i).ι).map (S'.keptOpen i).ι :=
    (S'.closureCenterIdeal_eq i).trans (map_eq_ker_subscheme_comp _ _).symm
  have hS : S.closureCenterIdeal i
      = ((S.centerOnStrict i).comap (S.keptOpen i).ι).map (S.keptOpen i).ι :=
    (S.closureCenterIdeal_eq i).trans (map_eq_ker_subscheme_comp _ _).symm
  rw [hS', hS]
  exact key

end EmbeddedSequencePushforward

end SchemeGeometry

end
