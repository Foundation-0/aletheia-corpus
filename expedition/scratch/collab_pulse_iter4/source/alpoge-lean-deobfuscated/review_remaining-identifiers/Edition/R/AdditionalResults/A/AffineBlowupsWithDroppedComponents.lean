/- Reading edition
Combines blowup restriction, Noetherianity and openness of the components contained in
each center to prove that the reconstructed total steps are blowups.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.A.AffineEmbeddingsAndSequenceDescent
import R.AdditionalResults.C.ClopenSchemeCoproductDecomposition
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.R.ReducednessOfSchemeTheoreticImage
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem noetherian_space_of_closed_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact (Scheme.Hom.isClosedEmbedding f).toIsEmbedding.toIsInducing.noetherianSpace

private theorem noetherian_space_of_open_immersion {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥B) : TopologicalSpace.NoetherianSpace ↥A := by
  have := h
  exact f.isOpenEmbedding.toIsEmbedding.toIsInducing.noetherianSpace

private theorem range_comp_base_eq_image2 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    Set.range ⇑(f ≫ g).base = ⇑g.base '' Set.range ⇑f.base := by
  ext x
  simp [Set.range_comp]

private theorem quasi_compact_off_center_inclusion2 {X X₁ : Scheme.{u}}
    (π : X₁ ⟶ X) (Z D : X.IdealSheafData) (h : TopologicalSpace.NoetherianSpace ↥X₁) :
    AlgebraicGeometry.QuasiCompact (offCenterInclusion π Z D) := by
  have := noetherian_space_of_open_immersion (Scheme.Opens.ι (totalTransformOffCenter π Z D))
    (noetherian_space_of_closed_immersion (D.comap π).subschemeι h)
  infer_instance

private theorem ker_eq_of_iso_over {A B T : Scheme.{u}} (f : A ⟶ T) (g : B ⟶ T)
    (e : A ≅ B) (h : e.hom ≫ g = f) : Scheme.Hom.ker f = Scheme.Hom.ker g := by
  have : CategoryTheory.IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  exact ker_eq_of_iso_factorization f g e.hom h

private theorem ker_comap_eq_of_preimage_subset {A X : Scheme.{u}} (a : A ⟶ X)
    (U : X.Opens) (V : A.Opens)
    (hle : ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) ⊆ ((V : A.Opens) : Set ↥A))
    [AlgebraicGeometry.QuasiCompact a]
    [AlgebraicGeometry.QuasiCompact (Scheme.Opens.ι V ≫ a)] :
    (Scheme.Hom.ker (Scheme.Opens.ι V ≫ a)).comap (Scheme.Opens.ι U)
      = (Scheme.Hom.ker a).comap (Scheme.Opens.ι U) := by
  have hPreimageSet : ((Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U) : (V.toScheme).Opens) :
        Set ↥(V.toScheme))
      = ⇑(Scheme.Opens.ι V).base ⁻¹' ((a ⁻¹ᵁ U : A.Opens) : Set ↥A) := rfl
  have hRangeV : Set.range ⇑(Scheme.Opens.ι V).base = ((V : A.Opens) : Set ↥A) :=
    Scheme.Opens.range_ι V
  have hrange : Set.range
        ⇑(Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V).base
      = Set.range ⇑(Scheme.Opens.ι (a ⁻¹ᵁ U)).base := by
    rw [range_comp_base_eq_image2, Scheme.Opens.range_ι, Scheme.Opens.range_ι, hPreimageSet,
      Set.image_preimage_eq_inter_range, hRangeV, Set.inter_eq_self_of_subset_left hle]
  have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
      (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
      (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange
  have h1 : ((Scheme.Opens.ι V ≫ a) ∣_ U) ≫ Scheme.Opens.ι U
      = Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ (Scheme.Opens.ι V ≫ a) :=
    morphismRestrict_ι (Scheme.Opens.ι V ≫ a) U
  have hcomm : (IsOpenImmersion.isoOfRangeEq
        (Scheme.Opens.ι (Scheme.Opens.ι V ⁻¹ᵁ (a ⁻¹ᵁ U)) ≫ Scheme.Opens.ι V)
        (Scheme.Opens.ι (a ⁻¹ᵁ U)) hrange).hom ≫ (a ∣_ U)
      = (Scheme.Opens.ι V ≫ a) ∣_ U := by
    refine (cancel_mono (Scheme.Opens.ι U)).mp ?_
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hfac]
    exact (Category.assoc _ _ _).trans h1.symm
  rw [comap_ker_eq_restrict_ker (Scheme.Opens.ι V ≫ a) U,
    comap_ker_eq_restrict_ker a U]
  exact ker_eq_of_iso_over _ _ _ hcomm

private theorem subscheme_iso_over_of_ideal_eq {X : Scheme.{u}} {J J' : X.IdealSheafData} (h : J = J')
    {T : Scheme.{u}} (f : T ⟶ X)
    (he : ∃ e : J'.subscheme ≅ T, e.hom ≫ f = J'.subschemeι) :
    ∃ e : J.subscheme ≅ T, e.hom ≫ f = J.subschemeι := by
  subst h
  exact he

private theorem component_image_of_clopen_embedding {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) (hf : Topology.IsOpenEmbedding f)
    (hClosed4 : IsClosed (Set.range f)) {T : Set A} (hT : T ∈ irreducibleComponents A) :
    f '' T ∈ irreducibleComponents B := by
  have hTIrred : IsIrreducible T := hT.1
  have hmax : ∀ ⦃D : Set B⦄, IsIrreducible D → f '' T ≤ D → D ≤ f '' T := by
    intro D hD hImageLe
    have hDSubRange : D ⊆ Set.range f := by
      by_contra hcon
      obtain ⟨z, hzMem, hz⟩ := Set.not_subset.mp hcon
      obtain ⟨a0, ha0⟩ := hTIrred.1
      have hw : (D ∩ Set.range f).Nonempty := ⟨f a0, hImageLe ⟨a0, ha0, rfl⟩, ⟨a0, rfl⟩⟩
      obtain ⟨y, -, hy1, hy2⟩ :=
        hD.2 (Set.range f) (Set.range f)ᶜ hf.isOpen_range hClosed4.isOpen_compl hw ⟨z, hzMem, hz⟩
      exact hy2 hy1
    have hpre : IsIrreducible (f ⁻¹' D) := by
      constructor
      · obtain ⟨b, hb⟩ := hD.1
        obtain ⟨a, rfl⟩ := hDSubRange hb
        exact ⟨a, hb⟩
      · intro O₁ O₂ hOpenOne hOpenTwo h₁ h₂
        obtain ⟨x₁, hxOne, hxOneMem⟩ := h₁
        obtain ⟨x₂, hxTwo, hxTwoMem⟩ := h₂
        obtain ⟨y, hyMem, hy1, hy2⟩ :=
          hD.2 (f '' O₁) (f '' O₂) (hf.isOpenMap _ hOpenOne) (hf.isOpenMap _ hOpenTwo)
            ⟨f x₁, hxOne, ⟨x₁, hxOneMem, rfl⟩⟩ ⟨f x₂, hxTwo, ⟨x₂, hxTwoMem, rfl⟩⟩
        obtain ⟨a₁, ha₁, haOneEq⟩ := hy1
        obtain ⟨a₂, ha₂, haTwoEq⟩ := hy2
        refine ⟨a₂, ?_, ?_, ha₂⟩
        · show f a₂ ∈ D
          rw [haTwoEq]
          exact hyMem
        · have haEq : a₂ = a₁ := hf.injective (haTwoEq.trans haOneEq.symm)
          rw [haEq]
          exact ha₁
    have hTPreimage : T ≤ f ⁻¹' D := fun x hx => hImageLe ⟨x, hx, rfl⟩
    intro y hy
    obtain ⟨a, rfl⟩ := hDSubRange hy
    exact ⟨a, hT.2 hpre hTPreimage hy, rfl⟩
  exact ⟨hTIrred.image f hf.continuous.continuousOn, hmax⟩

private def coprodSwapLast (A F G : Scheme.{u}) : (A ⨿ (F ⨿ G)) ⟶ ((A ⨿ G) ⨿ F) :=
  coprod.desc (coprod.inl ≫ coprod.inl) (coprod.desc coprod.inr (coprod.inr ≫ coprod.inl))

private def coprodSwapLastInv (A F G : Scheme.{u}) : ((A ⨿ G) ⨿ F) ⟶ (A ⨿ (F ⨿ G)) :=
  coprod.desc (coprod.desc coprod.inl (coprod.inr ≫ coprod.inr)) (coprod.inl ≫ coprod.inr)

private theorem is_iso_coprod_swap_last (A F G : Scheme.{u}) :
    CategoryTheory.IsIso (coprodSwapLast A F G) := by
  refine ⟨⟨coprodSwapLastInv A F G, ?_, ?_⟩⟩
  · refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodSwapLast, coprodSwapLastInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]
  · refine coprod.hom_ext (coprod.hom_ext ?_ ?_) ?_ <;>
      simp only [coprodSwapLast, coprodSwapLastInv, Category.assoc, coprod.inl_desc,
        coprod.inr_desc, coprod.inl_desc_assoc, coprod.inr_desc_assoc, Category.comp_id]

private theorem blowup_desc_with_identity_summand {A B F G : Scheme.{u}} (a : A ⟶ B) (g : G ⟶ B)
    (K : B.IdealSheafData) (J : (B ⨿ F).IdealSheafData)
    (hinl : J.comap (coprod.inl : B ⟶ B ⨿ F) = K)
    (hinr : J.comap (coprod.inr : F ⟶ B ⨿ F) = ⊤)
    (h : isBlowup (coprod.desc a g) K) :
    isBlowup (coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
      (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F)))) J := by
  have hJProp : isBlowup (coprod.map (coprod.desc a g) (𝟙 F)) J := by
    refine isBlowup.coprod_map ?_ ?_
    · rw [hinl]
      exact h
    · rw [hinr]
      exact identity_is_blowup_top _
  have := is_iso_coprod_swap_last A F G
  have hfac : coprodSwapLast A F G ≫ coprod.map (coprod.desc a g) (𝟙 F)
      = coprod.desc (a ≫ (coprod.inl : B ⟶ B ⨿ F))
        (coprod.desc (coprod.inr : F ⟶ B ⨿ F) (g ≫ (coprod.inl : B ⟶ B ⨿ F))) := by
    refine coprod.hom_ext ?_ (coprod.hom_ext ?_ ?_) <;>
      simp only [coprodSwapLast, Category.assoc, coprod.inl_desc, coprod.inr_desc,
        coprod.inl_desc_assoc, coprod.inr_desc_assoc, coprod.inl_map, coprod.inr_map,
        Category.id_comp]
  exact is_blowup_of_iso_factorization _ _ (coprodSwapLast A F G) hfac _ hJProp

namespace AffineSpaceEmbedding

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
  (S : AffineSpaceEmbedding k Y hDimY)

theorem strict_ideal_succ_eq_transform (i : ℕ) :
    S.strictIdeal (i + 1) =
      strictTransformIdeal (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i) :=
  S.strictIdeal_succ i

theorem strictInclusion_eq (j : ℕ) : S.strictInclusion j = (S.strictIdeal j).subschemeι := rfl

theorem noetherianSpace_strictSubscheme (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.stageScheme j)) :
    TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme j) :=
  noetherian_space_of_closed_immersion (S.strictInclusion j) h

def componentsUnionOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i)) : (S.strictSubscheme i).Opens :=
  ⟨S.componentsInCenterUnion i, h⟩

theorem coe_componentsUnionOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i)) :
    ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) =
      S.componentsInCenterUnion i := rfl

theorem mem_components_in_center_open (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i)) (x : ↥(S.strictSubscheme i)) :
    x ∈ S.componentsUnionOpen i h ↔ x ∈ S.componentsInCenterUnion i := Iff.rfl

theorem image_components_subset_center (i : ℕ) :
    ⇑(S.strictInclusion i).base '' (S.componentsInCenterUnion i) ⊆
      ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp hx
  exact ((S.mem_componentsInCenter i C).mp hC).2 (Set.mem_image_of_mem _ hxC)

theorem strict_step_range_subset_kept_open (i : ℕ) (_hi : i < S.length3)
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (hN' : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (i + 1)))
    (hopen : IsOpen (S.componentsInCenterUnion i)) :
    Set.range ⇑(S.strictStep i).base ⊆
      ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
  have := hN
  have hqc : AlgebraicGeometry.QuasiCompact
      (offCenterInclusion (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i)) :=
    quasi_compact_off_center_inclusion2 _ _ _ hN'
  have hClosedEmb : Topology.IsClosedEmbedding ⇑(S.strictInclusion i).base :=
    Scheme.Hom.isClosedEmbedding (S.strictInclusion i)
  have hOpenSetSpec : ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      = (S.componentsInCenterUnion i)ᶜ := by
    rw [S.coe_keptOpen i, S.droppedClosed_eq_union i]
  have hImageClosed2 : IsClosed (⇑(S.strictInclusion i).base ''
      ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))) := by
    refine hClosedEmb.isClosedMap _ ?_
    rw [hOpenSetSpec]
    exact hopen.isClosed_compl
  have hsub : (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
        ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))
      ⊆ ⇑(S.strictInclusion i).base ''
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
    rintro w ⟨hw, hw'⟩
    have hwRange : w ∈ Set.range ⇑(S.strictInclusion i).base := by
      rw [Scheme.IdealSheafData.range_subschemeι (S.strictIdeal i)]
      exact hw
    obtain ⟨z, rfl⟩ := hwRange
    refine ⟨z, ?_, rfl⟩
    rw [hOpenSetSpec]
    intro hz
    exact hw' (S.image_components_subset_center i ⟨z, hz, rfl⟩)
  have hClosed4 : closure (⇑(S.stepMap3 i).base ⁻¹'
        (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i))))
      ⊆ ⇑(S.stepMap3 i).base ⁻¹' (⇑(S.strictInclusion i).base ''
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))) :=
    closure_minimal (Set.preimage_mono hsub)
      (hImageClosed2.preimage (S.stepMap3 i).base.hom.continuous)
  rintro _ ⟨x, rfl⟩
  have h1 : ⇑(S.strictInclusion (i + 1)).base x ∈
      ((S.strictIdeal (i + 1)).support : Set ↥(S.stageScheme (i + 1))) := by
    rw [← Scheme.IdealSheafData.range_subschemeι (S.strictIdeal (i + 1))]
    exact Set.mem_range_self x
  rw [S.strictIdeal_succ i, strict_support_eq_closure_preimage] at h1
  have h2 := hClosed4 h1
  have he : ⇑(S.strictInclusion i).base (⇑(S.strictStep i).base x)
      = ⇑(S.stepMap3 i).base (⇑(S.strictInclusion (i + 1)).base x) := by
    have h := congrArg (fun m : S.strictSubscheme (i + 1) ⟶ S.stageScheme i => ⇑m.base x) (S.strictStep_comm i)
    simpa using h
  have h3 : ⇑(S.strictInclusion i).base (⇑(S.strictStep i).base x) ∈
      ⇑(S.strictInclusion i).base ''
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
    rw [he]
    exact h2
  obtain ⟨z, hz, hzeq⟩ := h3
  have hzEq : z = ⇑(S.strictStep i).base x := hClosedEmb.injective hzeq
  rw [← hzEq]
  exact hz

theorem dropped_subscheme_iso_center_open (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.strictSubscheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (hopen : IsOpen (S.componentsInCenterUnion i)) :
    ∃ e : S.droppedSubscheme i ≅ Scheme.Opens.toScheme (S.componentsUnionOpen i hopen),
      e.hom ≫ Scheme.Opens.ι (S.componentsUnionOpen i hopen) = S.droppedInclusion i := by
  have := hN
  have hC : IsClosed ((S.componentsUnionOpen i hopen : (S.strictSubscheme i).Opens) :
      Set ↥(S.strictSubscheme i)) := S.isClosed_componentsInCenterUnion i
  have hIdealEq : S.droppedIdeal i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.componentsUnionOpen i hopen : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)), hC⟩ :
            TopologicalSpace.Closeds ↥(S.strictSubscheme i)) := by
    rw [S.droppedIdeal_eq i]
    congr 1
    exact TopologicalSpace.Closeds.ext (S.droppedClosed_eq_union i)
  exact subscheme_iso_over_of_ideal_eq hIdealEq _
    (exists_vanishing_iso_of_isClosed (S.componentsUnionOpen i hopen) hC)

private theorem is_blowup_coprod_desc_of_kept_open (i : ℕ)
    [AlgebraicGeometry.IsReduced (S.strictSubscheme i)]
    (hN : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (hopen : IsOpen (S.componentsInCenterUnion i))
    (hf : Set.range ⇑(S.strictStep i).base ⊆ Set.range ⇑(S.keptOpen i).ι.base)
    (hFactorEq19 : isBlowup (IsOpenImmersion.lift (S.keptOpen i).ι (S.strictStep i) hf)
      ((S.centerOnStrict i).comap (S.keptOpen i).ι)) :
    isBlowup (coprod.desc (S.strictStep i) (S.droppedInclusion i)) (S.closureCenterIdeal i) := by
  have := hN
  have hOpenSetSpec : ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      = (S.componentsInCenterUnion i)ᶜ := by
    rw [S.coe_keptOpen i, S.droppedClosed_eq_union i]
  have hOpenSupport : ((S.componentsUnionOpen i hopen : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      = S.componentsInCenterUnion i := rfl
  have hcompl : IsCompl (S.keptOpen i) (S.componentsUnionOpen i hopen) := by
    constructor
    · rw [disjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_inf, hOpenSetSpec, hOpenSupport, TopologicalSpace.Opens.coe_bot]
      exact Set.compl_inter_self _
    · rw [codisjoint_iff]
      refine TopologicalSpace.Opens.ext ?_
      rw [TopologicalSpace.Opens.coe_sup, hOpenSetSpec, hOpenSupport, TopologicalSpace.Opens.coe_top]
      exact Set.compl_union_self _
  obtain ⟨e', he2⟩ := S.dropped_subscheme_iso_center_open i hN hopen
  have hg : Set.range ⇑(S.droppedInclusion i).base ⊆ Set.range ⇑(S.componentsUnionOpen i hopen).ι.base := by
    rw [← he2]
    rintro _ ⟨z, rfl⟩
    exact ⟨⇑e'.hom.base z, by simp⟩
  have hLiftEq15 : IsOpenImmersion.lift (S.componentsUnionOpen i hopen).ι (S.droppedInclusion i) hg = e'.hom := by
    refine (cancel_mono (S.componentsUnionOpen i hopen).ι).mp ?_
    rw [IsOpenImmersion.lift_fac, he2]
  have : CategoryTheory.IsIso
      (IsOpenImmersion.lift (S.componentsUnionOpen i hopen).ι (S.droppedInclusion i) hg) := by
    rw [hLiftEq15]
    infer_instance
  have hOpenNoetherian : TopologicalSpace.NoetherianSpace ↥((S.keptOpen i).toScheme) :=
    noetherian_space_of_open_immersion (S.keptOpen i).ι hN
  have hSubNoetherian : TopologicalSpace.NoetherianSpace
      ↥(((S.centerOnStrict i).comap (S.keptOpen i).ι).subscheme) :=
    noetherian_space_of_closed_immersion
      ((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι hOpenNoetherian
  have hQuasiCompact3 : AlgebraicGeometry.QuasiCompact
      ((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι := inferInstance
  have hQuasiCompact4 : AlgebraicGeometry.QuasiCompact
      (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
        (S.keptOpen i).ι) := inferInstance
  have hComapEq : (S.closureCenterIdeal i).comap (S.keptOpen i).ι
      = (S.centerOnStrict i).comap (S.keptOpen i).ι := by
    rw [S.closureCenterIdeal_eq i]
    exact comap_ker_subscheme_open_immersion _ _
  have hComapTop : (S.closureCenterIdeal i).comap (S.componentsUnionOpen i hopen).ι = ⊤ := by
    rw [S.closureCenterIdeal_eq i]
    refine comap_eq_top_of_avoids_support _ _ ?_
    intro x hx
    have hx' : ⇑(S.componentsUnionOpen i hopen).ι.base x ∈
        ((Scheme.Hom.ker (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
          (S.keptOpen i).ι)).support : Set ↥(S.strictSubscheme i)) := hx
    rw [Scheme.Hom.support_ker (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
      (S.keptOpen i).ι)] at hx'
    have hRangeEq : Set.range ⇑((((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
        (S.keptOpen i).ι)).base
        ⊆ ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rw [← Scheme.Opens.range_ι (S.keptOpen i)]
      rintro _ ⟨z, rfl⟩
      exact ⟨⇑(((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι).base z, by simp⟩
    have hOpenClosed2 : IsClosed
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rw [hOpenSetSpec]
      exact hopen.isClosed_compl
    have hmem := closure_minimal hRangeEq hOpenClosed2 hx'
    rw [hOpenSetSpec] at hmem
    refine hmem ?_
    have h0 : ⇑(S.componentsUnionOpen i hopen).ι.base x ∈
        Set.range ⇑(S.componentsUnionOpen i hopen).ι.base := Set.mem_range_self x
    rw [Scheme.Opens.range_ι] at h0
    exact h0
  have hOpenImm : ∀ b : Bool, AlgebraicGeometry.IsOpenImmersion
      (Bool.rec (motive := fun b : Bool =>
          (cond b (S.keptOpen i).toScheme (S.componentsUnionOpen i hopen).toScheme) ⟶ S.strictSubscheme i)
        (S.componentsUnionOpen i hopen).ι (S.keptOpen i).ι b) := by
    intro b
    cases b
    · exact inferInstanceAs
        (AlgebraicGeometry.IsOpenImmersion (S.componentsUnionOpen i hopen).ι)
    · exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion (S.keptOpen i).ι)
  refine isBlowup.of_open_cover _ _
    (fun b : Bool => cond b (S.keptOpen i).toScheme (S.componentsUnionOpen i hopen).toScheme)
    (Bool.rec (motive := fun b : Bool =>
        (cond b (S.keptOpen i).toScheme (S.componentsUnionOpen i hopen).toScheme) ⟶ S.strictSubscheme i)
      (S.componentsUnionOpen i hopen).ι (S.keptOpen i).ι) ?_ ?_
  · intro x
    by_cases hx : x ∈ S.componentsInCenterUnion i
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑(S.componentsUnionOpen i hopen).ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑(S.keptOpen i).ι.base
      rw [Scheme.Opens.range_ι, hOpenSetSpec]
      exact hx
  · intro b
    cases b
    · show isBlowup (pullback.snd (coprod.desc (S.strictStep i) (S.droppedInclusion i))
        (S.componentsUnionOpen i hopen).ι) ((S.closureCenterIdeal i).comap (S.componentsUnionOpen i hopen).ι)
      rw [hComapTop]
      obtain ⟨e, he1, _⟩ :=
        pullback_desc_compl_right_iso (S.strictStep i) (S.droppedInclusion i) hcompl hf hg
      have : CategoryTheory.IsIso (pullback.snd (coprod.desc (S.strictStep i) (S.droppedInclusion i))
          (S.componentsUnionOpen i hopen).ι) := by
        rw [← he1]
        infer_instance
      exact isBlowup.of_is_iso_top _
    · show isBlowup (pullback.snd (coprod.desc (S.strictStep i) (S.droppedInclusion i))
        (S.keptOpen i).ι) ((S.closureCenterIdeal i).comap (S.keptOpen i).ι)
      rw [hComapEq]
      obtain ⟨e, he1, _⟩ :=
        pullback_desc_compl_left_iso (S.strictStep i) (S.droppedInclusion i) hcompl hf hg
      exact is_blowup_of_iso_factorization _ _ e.hom he1 _ hFactorEq19

theorem isReduced_strictSubscheme [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j, j ≤ S.length3 → AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (j : ℕ) (hj : j ≤ S.length3) :
    AlgebraicGeometry.IsReduced (S.strictSubscheme j) := by
  revert hj
  induction j with
  | zero =>
    intro _
    have := S.embClosed
    have hq : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowupSequence.isoZero.inv) := inferInstance
    exact isReduced_ker_subscheme (S.emb ≫ S.blowupSequence.isoZero.inv)
  | succ n ih =>
    intro hj
    have hn : n < S.length3 := Nat.lt_of_succ_le hj
    have : AlgebraicGeometry.IsReduced (S.strictIdeal n).subscheme := ih (le_of_lt hn)
    have hNoetherianSucc : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (n + 1)) := by
      have : AlgebraicGeometry.IsNoetherian (S.stageScheme (n + 1)) := hN (n + 1) hj
      infer_instance
    have : AlgebraicGeometry.QuasiCompact
        (offCenterInclusion (S.stepMap3 n) (S.centerAt2 n) (S.strictIdeal n)) :=
      quasi_compact_off_center_inclusion2 _ _ _ hNoetherianSucc
    exact strict_transform_reduced_of_blowup (S.stepMap3 n) (S.centerAt2 n)
      (S.strictIdeal n) (S.blowupSequence.step_center_spec n hn)

theorem isBlowup_totalStep_of_coprod (i : ℕ)
    (h : isBlowup (coprod.desc (S.strictStep i) (S.droppedInclusion i)) (S.closureCenterIdeal i)) :
    isBlowup (S.totalStep i) (S.totalCenter i) := by
  have hQuasiCompact3 : AlgebraicGeometry.QuasiCompact (S.closureCenterIdeal i).subschemeι := inferInstance
  have hQuasiCompact4 : AlgebraicGeometry.QuasiCompact ((S.closureCenterIdeal i).subschemeι ≫
      (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) := by
    have : AlgebraicGeometry.QuasiCompact
        (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) := instQuasiCompactInl _ _
    infer_instance
  have hinl : (S.totalCenter i).comap (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)
      = S.closureCenterIdeal i := by
    rw [S.totalCenter_eq i, comp_inl_ker_comap_inl,
      Scheme.IdealSheafData.ker_subschemeι]
  have hinr : (S.totalCenter i).comap (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) = ⊤ := by
    rw [S.totalCenter_eq i]
    exact comp_inl_ker_comap_inr_eq_top _
  exact blowup_desc_with_identity_summand (S.strictStep i) (S.droppedInclusion i) (S.closureCenterIdeal i) (S.totalCenter i)
    hinl hinr h

private theorem strict_step_lift_is_blowup (hres : BlowupRestrictionProperty.{u})
    (i : ℕ)
    (hi : i < S.length3) (hLevelsNoetherian : AlgebraicGeometry.IsNoetherian (S.stageScheme i))
    (hNoetherianSpace3 : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (hopen : IsOpen (S.componentsInCenterUnion i))
    (hf : Set.range ⇑(S.strictStep i).base ⊆ Set.range ⇑(S.keptOpen i).ι.base) :
    isBlowup (IsOpenImmersion.lift (S.keptOpen i).ι (S.strictStep i) hf)
      ((S.centerOnStrict i).comap (S.keptOpen i).ι) := by
  have := hLevelsNoetherian
  have := hNoetherianSpace3
  have hOpenSetSpec : ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      = (S.componentsInCenterUnion i)ᶜ := by
    rw [S.coe_keptOpen i, S.droppedClosed_eq_union i]
  have hOpenClosed : IsClosed ((S.keptOpen i : (S.strictSubscheme i).Opens) :
      Set ↥(S.strictSubscheme i)) := by
    rw [hOpenSetSpec]
    exact hopen.isClosed_compl
  have hOpenRange : Set.range ⇑(S.keptOpen i).ι.base
      = ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) :=
    Scheme.Opens.range_ι _
  have hClosedImm : AlgebraicGeometry.IsClosedImmersion ((S.keptOpen i).ι ≫ S.strictInclusion i) := by
    refine AlgebraicGeometry.IsClosedImmersion.of_isPreimmersion _ ?_
    have hImageClosed : IsClosed (⇑(S.strictInclusion i).base ''
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))) :=
      (Scheme.Hom.isClosedEmbedding (S.strictInclusion i)).isClosedMap _ hOpenClosed
    have hr : Set.range ⇑((S.keptOpen i).ι ≫ S.strictInclusion i).base
        = ⇑(S.strictInclusion i).base ''
          ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rw [range_comp_base_eq_image2, hOpenRange]
    have hfin : IsClosed (Set.range ⇑((S.keptOpen i).ι ≫ S.strictInclusion i).base) := by
      rw [hr]
      exact hImageClosed
    exact hfin
  have hComponents6 : ∀ T ∈ irreducibleComponents ↥((S.keptOpen i).toScheme),
      ¬ (⇑((S.keptOpen i).ι ≫ S.strictInclusion i).base '' T
        ⊆ ((S.centerAt2 i).support : Set ↥(S.stageScheme i))) := by
    intro T hT hsub
    have hImageComp : ⇑(S.keptOpen i).ι.base '' T
        ∈ irreducibleComponents ↥(S.strictSubscheme i) := by
      refine component_image_of_clopen_embedding _ (S.keptOpen i).ι.isOpenEmbedding ?_ hT
      rw [hOpenRange]
      exact hOpenClosed
    have hCompImage : ⇑((S.keptOpen i).ι ≫ S.strictInclusion i).base '' T
        = ⇑(S.strictInclusion i).base '' (⇑(S.keptOpen i).ι.base '' T) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨_, ⟨t, ht, rfl⟩, by simp⟩
      · rintro ⟨z, ⟨t, ht, rfl⟩, rfl⟩
        exact ⟨t, ht, by simp⟩
    rw [hCompImage] at hsub
    have hImageComponent : ⇑(S.keptOpen i).ι.base '' T ∈ S.componentsInCenter i := ⟨hImageComp, hsub⟩
    obtain ⟨t, ht⟩ := hT.1.1
    have h1 : ⇑(S.keptOpen i).ι.base t ∈ S.componentsInCenterUnion i :=
      Set.subset_sUnion_of_mem hImageComponent ⟨t, ht, rfl⟩
    have h2 : ⇑(S.keptOpen i).ι.base t
        ∈ ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rw [← hOpenRange]
      exact Set.mem_range_self t
    rw [hOpenSetSpec] at h2
    exact h2 h1
  have hQCStrict : AlgebraicGeometry.QuasiCompact (S.strictInclusion i) := inferInstance
  have hQCComp : AlgebraicGeometry.QuasiCompact ((S.keptOpen i).ι ≫ S.strictInclusion i) := inferInstance
  have hComplEq : ((S.strictInclusion i ⁻¹ᵁ (S.centerAt2 i).support.compl :
        (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      ⊆ ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
    intro x hx
    have hx' : ⇑(S.strictInclusion i).base x
        ∉ ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := hx
    rw [hOpenSetSpec]
    intro hfr
    exact hx' (S.image_components_subset_center i ⟨x, hfr, rfl⟩)
  have hSupportPreimage := ker_comap_eq_of_preimage_subset (S.strictInclusion i) (S.centerAt2 i).support.compl
    (S.keptOpen i) hComplEq
  have hKerEq7 : Scheme.Hom.ker (S.strictInclusion i) = S.strictIdeal i :=
    Scheme.IdealSheafData.ker_subschemeι (S.strictIdeal i)
  have hST : strictTransformIdeal (S.stepMap3 i) (S.centerAt2 i)
      (Scheme.Hom.ker ((S.keptOpen i).ι ≫ S.strictInclusion i)) = S.strictIdeal (i + 1) := by
    rw [S.strictIdeal_succ i]
    refine strict_ideal_eq_of_eq_off_center (S.stepMap3 i) (S.centerAt2 i) _ _ ?_
    rw [hSupportPreimage, hKerEq7]
  have hResApply := hres (S.stageScheme i) (S.stageScheme (i + 1)) ((S.keptOpen i).toScheme)
      ((S.keptOpen i).ι ≫ S.strictInclusion i) (S.stepMap3 i) (S.centerAt2 i)
      (S.blowupSequence.step_center_spec i hi) hComponents6
  rw [hST] at hResApply
  obtain ⟨ψ, hPsiLeft, hPsiRight⟩ := hResApply
  have : Mono ((S.keptOpen i).ι ≫ S.strictInclusion i) := inferInstance
  have hψ : ψ = IsOpenImmersion.lift (S.keptOpen i).ι (S.strictStep i) hf := by
    refine (cancel_mono ((S.keptOpen i).ι ≫ S.strictInclusion i)).mp ?_
    rw [hPsiLeft, ← Category.assoc, IsOpenImmersion.lift_fac]
    exact (S.strictStep_comm i).symm
  rw [hψ] at hPsiRight
  rw [Scheme.IdealSheafData.comap_comp] at hPsiRight
  exact hPsiRight

end AffineSpaceEmbedding

def AffineComponentsInCenterOpen (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i < (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3 →
      IsOpen ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).componentsInCenterUnion i)

def AffineLevelsNoetherian (A : PrincipalizationAlgorithm.{u}) (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (i : ℕ),
    i ≤ (AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).length3 →
      AlgebraicGeometry.IsNoetherian ((AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY).stageScheme i)

theorem affine_total_steps_are_blowups (A : PrincipalizationAlgorithm.{u})
    (hClosedEmbed : AffineEmbeddingAvoidingComponents.{u})
    (hNormalCrossings2 : AffineSpaceEmptyBoundarySNC.{u}) (hSmooth31 : AffineSpaceProjectionSmooth.{u})
    (hiso : AffineComponentsInCenterOpen A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hLocal55 : AffineLevelsNoetherian A hClosedEmbed hNormalCrossings2 hSmooth31)
    (hres : BlowupRestrictionProperty.{u}) :
    affineTotalStepsAreBlowups A hClosedEmbed hNormalCrossings2 hSmooth31 := by
  intro k _ _ Y hDimY _ _ _ _
  set S := AffineSpaceEmbedding.ofEmbeddingHypotheses A hClosedEmbed hNormalCrossings2 hSmooth31 k Y hDimY with hS4
  intro i hi
  have hopen : IsOpen (S.componentsInCenterUnion i) := hiso k Y hDimY i hi
  have hLevelsNoetherian : ∀ j, j ≤ S.length3 → TopologicalSpace.NoetherianSpace ↥(S.stageScheme j) := by
    intro j hj
    have : AlgebraicGeometry.IsNoetherian (S.stageScheme j) := hLocal55 k Y hDimY j hj
    infer_instance
  have hNoetherianSpace3 : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
    S.noetherianSpace_strictSubscheme i (hLevelsNoetherian i (le_of_lt hi))
  have hStrictReduced : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
    S.isReduced_strictSubscheme (fun j hj => hLocal55 k Y hDimY j hj) i (le_of_lt hi)
  have hf : Set.range ⇑(S.strictStep i).base ⊆ Set.range ⇑(S.keptOpen i).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact S.strict_step_range_subset_kept_open i hi hNoetherianSpace3 (hLevelsNoetherian (i + 1) hi) hopen
  have hFactorEq19 := S.strict_step_lift_is_blowup hres i hi (hLocal55 k Y hDimY i (le_of_lt hi))
    hNoetherianSpace3 hopen hf
  rw [S.totalTower_map_succ i]
  exact S.isBlowup_totalStep_of_coprod i
    (AffineSpaceEmbedding.is_blowup_coprod_desc_of_kept_open S i hNoetherianSpace3 hopen hf hFactorEq19)

end SchemeGeometry

end
