/- Reading edition
Shows the levels and strict subschemes of an embedded blowup sequence are Noetherian,
splits strict subschemes into open component unions and kept opens, and combines these to
prove total stage steps are blowups.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.B.BlowupDescentAlongOpenCovers
import R.AdditionalResults.B.BlowupProperOverNoetherian
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.N.NoetherianBlowupSequenceLevels
import R.AdditionalResults.S.StrictTransformAsSaturation
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.S.StrictTransformKernelsAndSupports
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.B.BlowupRestrictionToClosedSubschemes
import R.AdditionalResults.S.SmoothSchemeStalksAndComponents
import R.AdditionalResults.E.EmbeddingDataAndFieldBaseChange
import R.AdditionalResults.C.ClopenSchemeCoproductDecomposition
import R.AdditionalResults.S.SchemeCoproductClosedImmersions
import R.AdditionalResults.R.ReducednessOfSchemeTheoreticImage
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.A.AffineBlowupsWithDroppedComponents
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

variable (S : EmbeddedSequenceData k Y hDimY)

theorem isNoetherian_level (i : ℕ) (hi : i ≤ S.length3) :
    AlgebraicGeometry.IsNoetherian (S.stageScheme i) := by
  have hkNoetherian : IsNoetherianRing ↥(CommRingCat.of k) := by
    show IsNoetherianRing k
    infer_instance
  have hspec : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of k)) :=
    AlgebraicGeometry.isNoetherian_Spec.mpr hkNoetherian
  have hSchemeNoeth : AlgebraicGeometry.IsNoetherian S.ambient2 :=
    noetherian_of_finite_type S.ambientStructureMap
  have h0 : AlgebraicGeometry.IsNoetherian (S.blowupSequence.obj2 0) :=
    noetherian_of_iso S.blowupSequence.isoZero.symm
  revert hi
  induction i with
  | zero =>
    intro _
    exact h0
  | succ n ih =>
    intro hi
    have hn : AlgebraicGeometry.IsNoetherian (S.blowupSequence.obj2 n) :=
      ih (Nat.le_of_succ_le hi)
    exact noetherian_of_blowup (S.blowupSequence.step_center_spec n hi)

theorem strictInclusion_eq (j : ℕ) :
    S.strictInclusion j = (S.strictIdeal j).subschemeι := rfl

private theorem noetherianSpace_of_closedImmersion
    {Z X : Scheme.{u}} (f : Z ⟶ X) [AlgebraicGeometry.IsClosedImmersion f]
    (h : TopologicalSpace.NoetherianSpace ↥X) :
    TopologicalSpace.NoetherianSpace ↥Z := by
  have := h
  have hClosedEmb := AlgebraicGeometry.Scheme.Hom.isClosedEmbedding f
  exact hClosedEmb.toIsEmbedding.toIsInducing.noetherianSpace

theorem noetherianSpace_strictSubscheme (j : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.stageScheme j)) :
    TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme j) :=
  noetherianSpace_of_closedImmersion (S.strictIdeal j).subschemeι h

theorem quasiCompact_strictTransform_aux (i : ℕ)
    (h : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (i + 1))) :
    AlgebraicGeometry.QuasiCompact
      (offCenterInclusion (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i)) := by
  have := h
  exact quasi_compact_off_center_inclusion2 _ _ _

def componentsUnionOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i)) : (S.strictSubscheme i).Opens :=
  ⟨S.componentsInCenterUnion i, h⟩

theorem coe_componentsUnionOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i)) :
    ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) =
      S.componentsInCenterUnion i := rfl

theorem disjoint_components_keptOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i))
    (_hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)) :
    Disjoint ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : x ∈ S.componentsInCenterUnion i := hx
  have h2 : x ∈ closure (S.componentsInCenterUnion i) := subset_closure h1
  exact hx' h2

theorem components_union_keptOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)) :
    ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) ∪
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) = Set.univ := by
  have := hn
  rw [S.coe_componentsUnionOpen i h, S.coe_keptOpen i, S.droppedClosed_eq_union i]
  exact Set.union_compl_self _

theorem isCompl_components_keptOpen (i : ℕ) (h : IsOpen (S.componentsInCenterUnion i))
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i)) :
    IsCompl (S.componentsUnionOpen i h) (S.keptOpen i) := by
  have hd := S.disjoint_components_keptOpen i h hn
  have hu := S.components_union_keptOpen i h hn
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot,
      ← Set.disjoint_iff_inter_eq_empty]
    exact hd
  · rw [codisjoint_iff]
    refine TopologicalSpace.Opens.ext ?_
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top]
    exact hu

theorem coe_keptOpen_eq_compl (i : ℕ) :
    ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) =
      ((S.droppedClosed i : TopologicalSpace.Closeds ↥(S.strictSubscheme i)) :
        Set ↥(S.strictSubscheme i))ᶜ := rfl

theorem isClosed_keptOpen (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (h : IsOpen (S.componentsInCenterUnion i)) :
    IsClosed ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
  have := hn
  have hc : ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
      = (S.componentsInCenterUnion i)ᶜ := by
    rw [S.coe_keptOpen_eq_compl i, S.droppedClosed_eq_union i]
  rw [hc]
  exact isClosed_compl_iff.mpr h

theorem image_components_subset_center (i : ℕ) :
    ⇑(S.strictInclusion i).base '' (S.componentsInCenterUnion i) ⊆
      ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
  rintro x ⟨y, hy, rfl⟩
  rw [S.componentsInCenterUnion_eq i, Set.mem_sUnion] at hy
  obtain ⟨C, hC, hyC⟩ := hy
  exact ((S.mem_componentsInCenter i C).mp hC).2 ⟨y, hyC, rfl⟩

theorem closureCenter_support_subset_keptOpen (i : ℕ)
    (hn : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i))
    (h : IsOpen (S.componentsInCenterUnion i)) :
    ((S.closureCenterIdeal i).support : Set ↥(S.strictSubscheme i)) ⊆
      ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
  have := hn
  have hKeptOpenEq : ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) =
      (S.componentsInCenterUnion i)ᶜ := by
    rw [S.coe_keptOpen i, S.droppedClosed_eq_union i]
  have hOpenEmb := (S.keptOpen i).ι.isOpenEmbedding
  have hNoetherian8 := hOpenEmb.toIsEmbedding.toIsInducing.noetherianSpace
  have hNoetherianSub := noetherianSpace_of_closedImmersion
    ((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι hNoetherian8
  have hqc : AlgebraicGeometry.QuasiCompact
      (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι ≫
        (S.keptOpen i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hr : Set.range ⇑(S.keptOpen i).ι.base =
      ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) :=
    (S.keptOpen i).range_ι
  rw [S.closureCenterIdeal_eq i, Scheme.Hom.support_ker, hKeptOpenEq]
  refine closure_minimal ?_ h.isClosed_compl
  rintro y ⟨z, rfl⟩
  rw [← hKeptOpenEq, ← hr]
  exact ⟨_, rfl⟩

theorem isReduced_strictSubscheme [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j))
    (i : ℕ) (hi : i ≤ S.length3) :
    AlgebraicGeometry.IsReduced (S.strictSubscheme i) := by
  revert hi
  induction i with
  | zero =>
    intro _
    have hq : AlgebraicGeometry.QuasiCompact S.emb := inferInstance
    have hQuasiCompact4 : AlgebraicGeometry.QuasiCompact (S.emb ≫ S.blowupSequence.isoZero.inv) :=
      inferInstance
    exact isReduced_ker_subscheme (S.emb ≫ S.blowupSequence.isoZero.inv)
  | succ n ih =>
    intro hi
    have hReduced24 : AlgebraicGeometry.IsReduced (S.strictIdeal n).subscheme :=
      ih (Nat.le_of_succ_le hi)
    have hno : AlgebraicGeometry.IsNoetherian (S.stageScheme (n + 1)) := hN (n + 1) hi
    have hqc : AlgebraicGeometry.QuasiCompact
        (offCenterInclusion (S.stepMap3 n) (S.centerAt2 n) (S.strictIdeal n)) :=
      SchemeGeometry.quasi_compact_off_center_inclusion
        (S.stepMap3 n) (S.centerAt2 n) (S.strictIdeal n)
    exact strict_transform_reduced_of_blowup (S.stepMap3 n) (S.centerAt2 n)
      (S.strictIdeal n) (S.blowupSequence.step_center_spec n hi)

private theorem range_inl_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' V := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base z) = a.base z := by
      have h := congrArg (fun f : A ⟶ X => f.base z) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact ha z
  · intro z hz
    by_contra hzBound
    have hz2 : z ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := by
      rw [range_inr_eq_compl_range_inl]
      exact hzBound
    obtain ⟨y, rfl⟩ := hz2
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj hz (hb y)

private theorem range_inr_eq_preimage {A B X : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (V W : Set ↥X) (hdisj : Disjoint V W)
    (ha : ∀ x : ↥A, a.base x ∈ V) (hb : ∀ y : ↥B, b.base y ∈ W) :
    Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base = ⇑(coprod.desc a b).base ⁻¹' W := by
  apply Set.Subset.antisymm
  · rintro _ ⟨y, rfl⟩
    have h1 : (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
      have h := congrArg (fun f : B ⟶ X => f.base y) (coprod.inr_desc a b)
      exact h
    rw [Set.mem_preimage, h1]
    exact hb y
  · intro z hz
    rw [range_inr_eq_compl_range_inl]
    intro hxRange
    obtain ⟨x, rfl⟩ := hxRange
    have h1 : (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
      have h := congrArg (fun f : A ⟶ X => f.base x) (coprod.inl_desc a b)
      exact h
    rw [Set.mem_preimage, h1] at hz
    exact Set.disjoint_left.mp hdisj (ha x) hz

private theorem exists_iso_vanishing_clopen {X : Scheme.{u}}
    [AlgebraicGeometry.IsReduced X] (C : X.Opens)
    (hC : IsClosed ((C : Set ↥X))) (J : X.IdealSheafData)
    (hIndexJ : J = Scheme.IdealSheafData.vanishingIdeal
      (⟨(C : Set ↥X), hC⟩ : TopologicalSpace.Closeds ↥X)) :
    ∃ e : J.subscheme ≅ C.toScheme, e.hom ≫ C.ι = J.subschemeι := by
  subst hIndexJ
  exact exists_vanishing_iso_of_isClosed C hC

private theorem isBlowup_strictTransform_restrict {X X₁ S₀ : Scheme.{u}} (j : S₀ ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion j] [Mono j]
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (π : X₁ ⟶ X) (Z : X.IdealSheafData)
    (hπ : isBlowup π Z) (D : X.IdealSheafData) (hD : Scheme.Hom.ker j = D)
    (q : (strictTransformIdeal π Z D).subscheme ⟶ S₀)
    (hq : q ≫ j = (strictTransformIdeal π Z D).subschemeι ≫ π) :
    isBlowup q (Z.comap j) := by
  subst hD
  have h2 := strict_transform_map_comp j π Z
  have h3 : q = strictTransformMap j π Z := by
    rw [← cancel_mono j, hq, h2]
  rw [h3]
  exact is_blowup_strict_transform_map j π Z hπ

private theorem isBlowup_coprod_desc {A A' F : Scheme.{u}} (g : A' ⟶ A) (j : F ⟶ A)
    (I : A.IdealSheafData) (V W : A.Opens)
    (hdisj : Disjoint ((V : Set ↥A)) ((W : Set ↥A)))
    (hcov : (V : Set ↥A) ∪ (W : Set ↥A) = Set.univ)
    (hgV : ∀ x : ↥A', g.base x ∈ (V : Set ↥A))
    (hRangeMem6 : ∀ y : ↥F, j.base y ∈ (W : Set ↥A))
    (e : F ≅ W.toScheme) (he : e.hom ≫ W.ι = j)
    (hRestrictAux : I.comap W.ι = ⊤)
    (restrictedMap : A' ⟶ V.toScheme) (hRestrictEq12 : restrictedMap ≫ V.ι = g)
    (hBlowup3 : isBlowup restrictedMap (I.comap V.ι)) :
    isBlowup (coprod.desc g j) I := by
  have hInlRange : Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ V).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_inl_eq_preimage g j _ _ hdisj hgV hRangeMem6
  have hInrRange : Set.range ⇑(coprod.inr : F ⟶ A' ⨿ F).base
      = Set.range ⇑(coprod.desc g j ⁻¹ᵁ W).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact range_inr_eq_preimage g j _ _ hdisj hgV hRangeMem6
  obtain ⟨δ, hδ⟩ : ∃ δ : A' ≅ (coprod.desc g j ⁻¹ᵁ V).toScheme,
      δ.hom ≫ (coprod.desc g j ⁻¹ᵁ V).ι = (coprod.inl : A' ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hInlRange, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hInlRange⟩
  obtain ⟨ε, hε⟩ : ∃ ε : F ≅ (coprod.desc g j ⁻¹ᵁ W).toScheme,
      ε.hom ≫ (coprod.desc g j ⁻¹ᵁ W).ι = (coprod.inr : F ⟶ A' ⨿ F) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hInrRange, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hInrRange⟩
  have hDeltaComp : δ.hom ≫ (coprod.desc g j ∣_ V) = restrictedMap := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hδ,
      coprod.inl_desc, hRestrictEq12]
  have hEpsComp : ε.hom ≫ (coprod.desc g j ∣_ W) = e.hom := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, hε,
      coprod.inr_desc, he]
  have hV : isBlowup (coprod.desc g j ∣_ V) (I.comap V.ι) := by
    have hb := hBlowup3.comp_iso δ.symm
    rw [← hDeltaComp, Iso.symm_hom, Iso.inv_hom_id_assoc] at hb
    exact hb
  have hRestrictIso3 : IsIso (coprod.desc g j ∣_ W) := by
    have hw : (coprod.desc g j ∣_ W) = ε.inv ≫ e.hom := by
      rw [← hEpsComp, Iso.inv_hom_id_assoc]
    rw [hw]
    infer_instance
  have hW : isBlowup (coprod.desc g j ∣_ W) (I.comap W.ι) := by
    rw [hRestrictAux]
    exact isBlowup.of_is_iso_top _
  have hBoolOpenImm : ∀ b : Bool,
      IsOpenImmersion (Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion V.ι)
    · exact (inferInstance : IsOpenImmersion W.ι)
  refine isBlowup.of_open_cover (coprod.desc g j) I
      (fun b : Bool => Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b)
      (fun b : Bool => Bool.rec (motive := fun b =>
        (Bool.rec (motive := fun _ => Scheme.{u}) V.toScheme W.toScheme b) ⟶ A) V.ι W.ι b) ?_ ?_
  · intro x
    by_cases hx : x ∈ (V : Set ↥A)
    · refine ⟨false, ?_⟩
      show x ∈ Set.range ⇑V.ι.base
      rw [Scheme.Opens.range_ι]
      exact hx
    · refine ⟨true, ?_⟩
      show x ∈ Set.range ⇑W.ι.base
      rw [Scheme.Opens.range_ι]
      have hxu : x ∈ (V : Set ↥A) ∪ (W : Set ↥A) := by rw [hcov]; trivial
      exact hxu.resolve_left hx
  · intro b
    cases b
    · show isBlowup (pullback.snd (coprod.desc g j) V.ι) (I.comap V.ι)
      have hb := hV.comp_iso (pullbackRestrictIsoRestrict (coprod.desc g j) V)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb
    · show isBlowup (pullback.snd (coprod.desc g j) W.ι) (I.comap W.ι)
      have hb := hW.comp_iso (pullbackRestrictIsoRestrict (coprod.desc g j) W)
      rwa [pullbackRestrictIsoRestrict_hom_morphismRestrict] at hb

theorem isBlowup_strictDropped [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.QuasiCompact hDimY] (i : ℕ) (hi : i < S.length3)
    (h : IsOpen (S.componentsInCenterUnion i))
    (hN : ∀ j ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme j)) :
    isBlowup (coprod.desc (S.strictStep i) (S.droppedInclusion i)) (S.closureCenterIdeal i) := by
  have hLevelNoeth : AlgebraicGeometry.IsNoetherian (S.stageScheme i) := hN i hi.le
  have hn1 : AlgebraicGeometry.IsNoetherian (S.stageScheme (i + 1)) := hN (i + 1) hi
  have hNoethSpace : TopologicalSpace.NoetherianSpace ↥(S.stageScheme i) := inferInstance
  have hNoethSucc : TopologicalSpace.NoetherianSpace ↥(S.stageScheme (i + 1)) := inferInstance
  have hStrictNoeth : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme i) :=
    S.noetherianSpace_strictSubscheme i hNoethSpace
  have hStrictSuccNoeth : TopologicalSpace.NoetherianSpace ↥(S.strictSubscheme (i + 1)) :=
    S.noetherianSpace_strictSubscheme (i + 1) hNoethSucc
  have hReduced24 : AlgebraicGeometry.IsReduced (S.strictSubscheme i) :=
    S.isReduced_strictSubscheme hN i hi.le
  have hMapQuasiCompact2 : AlgebraicGeometry.QuasiCompact
      (offCenterInclusion (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i)) :=
    S.quasiCompact_strictTransform_aux i hNoethSucc
  have hUc : IsClosed ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
    rw [S.coe_componentsUnionOpen i h]
    exact S.isClosed_componentsInCenterUnion i
  have hFI : S.droppedIdeal i
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)), hUc⟩ :
            TopologicalSpace.Closeds ↥(S.strictSubscheme i)) := by
    rw [S.droppedIdeal_eq i]
    congr 1
    refine TopologicalSpace.Closeds.ext ?_
    show ((S.droppedClosed i : TopologicalSpace.Closeds ↥(S.strictSubscheme i)) :
        Set ↥(S.strictSubscheme i)) =
      ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))
    rw [S.droppedClosed_eq_union i, S.coe_componentsUnionOpen i h]
  obtain ⟨e, he⟩ := exists_iso_vanishing_clopen (S.componentsUnionOpen i h) hUc
    (S.droppedIdeal i) hFI
  have hMapsCompat : isBlowup (S.strictStep i) (S.centerOnStrict i) := by
    have hln : AlgebraicGeometry.IsLocallyNoetherian (S.stageScheme (i + 1)) := inferInstance
    have hmono : Mono (S.strictInclusion i) := inferInstance
    exact isBlowup_strictTransform_restrict (S.strictInclusion i) (S.stepMap3 i) (S.centerAt2 i)
      (S.blowupSequence.step_center_spec i hi) (S.strictIdeal i) (by simp) (S.strictStep i)
      (S.strictStep_comm i)
  have hStepMaps : ∀ x : ↥(S.strictSubscheme (i + 1)),
      (S.strictStep i).base x ∈
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
    have hKeptClosed : IsClosed ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) :=
      S.isClosed_keptOpen i hStrictNoeth h
    have hImageClosed : IsClosed (⇑(S.strictInclusion i).base ''
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))) :=
      (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictInclusion i)).isClosedMap _ hKeptClosed
    have hsub : (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
          ((S.centerAt2 i).support : Set ↥(S.stageScheme i)))
        ⊆ ⇑(S.strictInclusion i).base ''
            ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rintro y ⟨hy, hy2⟩
      rw [← Scheme.IdealSheafData.range_subschemeι] at hy
      obtain ⟨z, rfl⟩ := hy
      refine ⟨z, ?_, rfl⟩
      by_contra hz
      refine absurd (S.image_components_subset_center i ⟨z, ?_, rfl⟩) hy2
      have hz' : z ∈ ((S.droppedClosed i : TopologicalSpace.Closeds ↥(S.strictSubscheme i)) :
          Set ↥(S.strictSubscheme i)) := by
        by_contra hz2
        exact hz (by rw [S.coe_keptOpen i]; exact hz2)
      rw [S.droppedClosed_eq_union i] at hz'
      exact hz'
    intro x
    have h1 : (S.strictInclusion (i + 1)).base x ∈
        ((S.strictIdeal (i + 1)).support : Set ↥(S.stageScheme (i + 1))) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x, rfl⟩
    rw [S.strictIdeal_succ i,
      strict_support_eq_closure_preimage (S.stepMap3 i) (S.centerAt2 i) (S.strictIdeal i)] at h1
    have h2 : closure (⇑(S.stepMap3 i).base ⁻¹'
          (((S.strictIdeal i).support : Set ↥(S.stageScheme i)) \
            ((S.centerAt2 i).support : Set ↥(S.stageScheme i))))
        ⊆ ⇑(S.stepMap3 i).base ⁻¹' (⇑(S.strictInclusion i).base ''
            ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i))) :=
      closure_minimal (Set.preimage_mono hsub)
        (hImageClosed.preimage (S.stepMap3 i).base.hom.continuous)
    obtain ⟨v, hvMem, hvEq⟩ := h2 h1
    have h3 : (S.strictInclusion i).base ((S.strictStep i).base x)
        = (S.stepMap3 i).base ((S.strictInclusion (i + 1)).base x) := by
      have hc := congrArg (fun f : S.strictSubscheme (i + 1) ⟶ S.stageScheme i => f.base x)
        (S.strictStep_comm i)
      simpa using hc
    have h4 : (S.strictInclusion i).base v = (S.strictInclusion i).base ((S.strictStep i).base x) := by
      rw [h3, hvEq]
    have h5 := (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (S.strictInclusion i)).injective h4
    rw [← h5]
    exact hvMem
  have hRangeEq : Set.range ⇑(𝟙 (S.strictSubscheme (i + 1))).base
      = Set.range ⇑(S.strictStep i ⁻¹ᵁ (S.keptOpen i)).ι.base := by
    rw [Scheme.Opens.range_ι]
    have hA : Set.range ⇑(𝟙 (S.strictSubscheme (i + 1))).base = Set.univ := by simp
    rw [hA]
    symm
    rw [Set.eq_univ_iff_forall]
    intro z
    exact hStepMaps z
  obtain ⟨ζ, hζ⟩ : ∃ ζ : S.strictSubscheme (i + 1) ≅ (S.strictStep i ⁻¹ᵁ (S.keptOpen i)).toScheme,
      ζ.hom ≫ (S.strictStep i ⁻¹ᵁ (S.keptOpen i)).ι = 𝟙 (S.strictSubscheme (i + 1)) :=
    ⟨IsOpenImmersion.isoOfRangeEq _ _ hRangeEq, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hRangeEq⟩
  have hRestrictEq12 : (ζ.hom ≫ (S.strictStep i ∣_ (S.keptOpen i))) ≫ (S.keptOpen i).ι
      = S.strictStep i := by
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, hζ, Category.id_comp]
  have hNoetherian8 : TopologicalSpace.NoetherianSpace ↥((S.keptOpen i).toScheme) :=
    ((S.keptOpen i).ι.isOpenEmbedding).toIsEmbedding.toIsInducing.noetherianSpace
  have hNoetherianSub : TopologicalSpace.NoetherianSpace
      ↥(((S.centerOnStrict i).comap (S.keptOpen i).ι).subscheme) :=
    noetherianSpace_of_closedImmersion
      ((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι hNoetherian8
  have hQuasiCompact3 : AlgebraicGeometry.QuasiCompact
      (((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hQuasiCompact4 : AlgebraicGeometry.QuasiCompact
      ((((S.centerOnStrict i).comap (S.keptOpen i).ι).subschemeι) ≫
        (S.keptOpen i).ι) :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hComapEq : (S.closureCenterIdeal i).comap (S.keptOpen i).ι
      = (S.centerOnStrict i).comap (S.keptOpen i).ι := by
    rw [S.closureCenterIdeal_eq i]
    exact comap_ker_subscheme_open_immersion _ _
  have hRestrictedMapsCompat : isBlowup (ζ.hom ≫ (S.strictStep i ∣_ (S.keptOpen i)))
      ((S.closureCenterIdeal i).comap (S.keptOpen i).ι) := by
    rw [hComapEq]
    exact (hMapsCompat.restrict2 (S.keptOpen i)).comp_iso ζ
  have hRestrictAux : (S.closureCenterIdeal i).comap (S.componentsUnionOpen i h).ι = ⊤ := by
    refine comap_eq_top_of_avoids_support _ _ ?_
    intro x hx
    have h1 : (S.componentsUnionOpen i h).ι.base x ∈
        ((S.keptOpen i : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) :=
      S.closureCenter_support_subset_keptOpen i hStrictNoeth h hx
    have h2 : (S.componentsUnionOpen i h).ι.base x ∈
        ((S.componentsUnionOpen i h : (S.strictSubscheme i).Opens) : Set ↥(S.strictSubscheme i)) := by
      rw [← Scheme.Opens.range_ι]
      exact ⟨x, rfl⟩
    exact Set.disjoint_left.mp (S.disjoint_components_keptOpen i h hStrictNoeth) h2 h1
  refine isBlowup_coprod_desc (S.strictStep i) (S.droppedInclusion i) (S.closureCenterIdeal i)
      (S.keptOpen i) (S.componentsUnionOpen i h) ((S.disjoint_components_keptOpen i h hStrictNoeth).symm)
      ?_ hStepMaps ?_ e he hRestrictAux (ζ.hom ≫ (S.strictStep i ∣_ (S.keptOpen i))) hRestrictEq12 hRestrictedMapsCompat
  · rw [Set.union_comm]
    exact S.components_union_keptOpen i h hStrictNoeth
  · intro y
    have hy : (S.droppedInclusion i).base y ∈ Set.range ⇑(S.componentsUnionOpen i h).ι.base := by
      refine ⟨e.hom.base y, ?_⟩
      have hc := congrArg (fun f : (S.droppedIdeal i).subscheme ⟶ S.strictSubscheme i => f.base y) he
      simpa using hc
    rwa [Scheme.Opens.range_ι] at hy

private def coprodReassocHom (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ⟶ (A ⨿ F) ⨿ T :=
  coprod.desc ((coprod.inl : A ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T))
    (coprod.desc (coprod.inr : T ⟶ (A ⨿ F) ⨿ T)
      ((coprod.inr : F ⟶ A ⨿ F) ≫ (coprod.inl : A ⨿ F ⟶ (A ⨿ F) ⨿ T)))

private def coprodReassocInv (A F T : Scheme.{u}) : (A ⨿ F) ⨿ T ⟶ A ⨿ (T ⨿ F) :=
  coprod.desc
    (coprod.desc (coprod.inl : A ⟶ A ⨿ (T ⨿ F))
      ((coprod.inr : F ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F))))
    ((coprod.inl : T ⟶ T ⨿ F) ≫ (coprod.inr : T ⨿ F ⟶ A ⨿ (T ⨿ F)))

private def coprodReassocIso (A F T : Scheme.{u}) : A ⨿ (T ⨿ F) ≅ (A ⨿ F) ⨿ T where
  hom := coprodReassocHom A F T
  inv := coprodReassocInv A F T
  hom_inv_id := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodReassocHom, coprodReassocInv, coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodReassocHom, coprodReassocInv, coprod.inl_desc, coprod.inr_desc]
  inv_hom_id := by
    refine coprod.hom_ext ?_ ?_
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodReassocHom, coprodReassocInv, coprod.inl_desc, coprod.inr_desc]
    · simp [coprodReassocHom, coprodReassocInv, coprod.inl_desc, coprod.inr_desc]

private theorem coprodReassocIso_hom (A F T : Scheme.{u}) :
    (coprodReassocIso A F T).hom = coprodReassocHom A F T := rfl

theorem isBlowup_totalStep_of_coprod (i : ℕ)
    (h : isBlowup (coprod.desc (S.strictStep i) (S.droppedInclusion i)) (S.closureCenterIdeal i)) :
    isBlowup (S.totalStep i) (S.totalCenter i) := by
  have hQuasiCompact3 : AlgebraicGeometry.QuasiCompact (S.closureCenterIdeal i).subschemeι := inferInstance
  have hQuasiCompact4 : AlgebraicGeometry.QuasiCompact
      ((S.closureCenterIdeal i).subschemeι ≫
        (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) := inferInstance
  have hKerEq : Scheme.Hom.ker (S.closureCenterIdeal i).subschemeι = S.closureCenterIdeal i := by simp
  have hl : (S.totalCenter i).comap (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)
      = S.closureCenterIdeal i := by
    rw [S.totalCenter_eq i,
      comp_inl_ker_comap_inl (Y := S.droppedAccum i) (S.closureCenterIdeal i).subschemeι, hKerEq]
  have hr : (S.totalCenter i).comap (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) = ⊤ := by
    rw [S.totalCenter_eq i,
      comp_inl_ker_comap_inr_eq_top (Y := S.droppedAccum i) (S.closureCenterIdeal i).subschemeι]
  have h₁ : isBlowup (coprod.desc (S.strictStep i) (S.droppedInclusion i))
      ((S.totalCenter i).comap (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) := by
    rw [hl]; exact h
  have h₂ : isBlowup (𝟙 (S.droppedAccum i))
      ((S.totalCenter i).comap (coprod.inr : S.droppedAccum i ⟶ S.totalStage i)) := by
    rw [hr]; exact identity_is_blowup_top _
  have hTwoStep := isBlowup.coprod_map h₁ h₂
  have hcomp :
      (coprodReassocIso (S.strictSubscheme (i + 1)) (S.droppedSubscheme i) (S.droppedAccum i)).hom ≫
          coprod.map (coprod.desc (S.strictStep i) (S.droppedInclusion i)) (𝟙 (S.droppedAccum i)) =
        S.totalStep i := by
    refine coprod.hom_ext ?_ ?_
    · simp [coprodReassocIso_hom, coprodReassocHom, EmbeddedSequenceData.totalStep,
        coprod.inl_desc, coprod.inr_desc]
    · refine coprod.hom_ext ?_ ?_ <;>
        simp [coprodReassocIso_hom, coprodReassocHom, EmbeddedSequenceData.totalStep,
          coprod.inl_desc, coprod.inr_desc]
  have hfin := hTwoStep.comp_iso
    (coprodReassocIso (S.strictSubscheme (i + 1)) (S.droppedSubscheme i) (S.droppedAccum i))
  rw [hcomp] at hfin
  exact hfin

end EmbeddedSequenceData

def EmbeddedSequenceData.HasOpenComponentUnions {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : EmbeddedSequenceData k Y hDimY) : Prop :=
  ∀ i < S.length3, IsOpen (S.componentsInCenterUnion i)

def EmbeddedSequenceData.LevelsNoetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {hDimY : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] (S : EmbeddedSequenceData k Y hDimY) : Prop :=
  ∀ i ≤ S.length3, AlgebraicGeometry.IsNoetherian (S.stageScheme i)

theorem totalStepsAreBlowups_of_open_noetherian {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] (S : EmbeddedSequenceData k Y hDimY)
    (hiso : EmbeddedSequenceData.HasOpenComponentUnions S) (hLocal55 : EmbeddedSequenceData.LevelsNoetherian S) :
    S.totalStepsAreBlowups := by
  intro i hi
  rw [S.totalTower_map_succ i]
  exact EmbeddedSequenceData.isBlowup_totalStep_of_coprod S i
    (EmbeddedSequenceData.isBlowup_strictDropped S i hi (hiso i hi) hLocal55)

def InducesOpenComponentUnions (A : PrincipalizationAlgorithm.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    (hDimY : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType hDimY]
    [AlgebraicGeometry.QuasiCompact hDimY] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsAffine Y] (D : EmbeddingDatum k Y hDimY),
    EmbeddedSequenceData.HasOpenComponentUnions (D.toEmbeddedData A)

theorem levelsNoetherian_of_embedding (A : PrincipalizationAlgorithm.{u}) (k : Type u) [Field k] [CharZero k]
    (Y : Scheme.{u}) (hDimY : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType hDimY] [AlgebraicGeometry.QuasiCompact hDimY]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    (D : EmbeddingDatum k Y hDimY) :
    EmbeddedSequenceData.LevelsNoetherian (D.toEmbeddedData A) := by
  intro i hi
  exact EmbeddedSequenceData.isNoetherian_level (D.toEmbeddedData A) i hi

theorem inducesBlowups_of_openComponents (A : PrincipalizationAlgorithm.{u}) (h : InducesOpenComponentUnions A) :
    inducesBlowups A := by
  intro k _ _ Y hDimY _ _ _ _ D
  exact totalStepsAreBlowups_of_open_noetherian (D.toEmbeddedData A) (h k Y hDimY D)
    (levelsNoetherian_of_embedding A k Y hDimY D)

def closureImageIdeal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem closureImageIdeal_eq {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    closureImageIdeal f C =
      Scheme.IdealSheafData.vanishingIdeal
        (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X) := rfl

theorem support_closureImageIdeal {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z) :
    ((closureImageIdeal f C).support : Set ↥X) = closure (⇑f.base '' C) := by
  rw [closureImageIdeal_eq]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal
    (⟨closure (⇑f.base '' C), isClosed_closure⟩ : TopologicalSpace.Closeds ↥X)

theorem support_closureImageIdeal_of_isClosed {X Z : Scheme.{u}} (f : Z ⟶ X) (C : Set ↥Z)
    (hC : IsClosed (⇑f.base '' C)) :
    ((closureImageIdeal f C).support : Set ↥X) = ⇑f.base '' C := by
  rw [support_closureImageIdeal f C, hC.closure_eq]

theorem isClopen_irreducibleComponent_of_smooth {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X)
    (hC : C ∈ irreducibleComponents ↥X) : IsClopen C :=
  smooth_component_is_clopen p inferInstance hC

theorem smooth_vanishingIdeal_clopen {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (C : Set ↥X) (hC : IsClopen C) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.isClosed⟩ : TopologicalSpace.Closeds ↥X)).subschemeι ≫ p) := by
  have hReduced : AlgebraicGeometry.IsReduced X := reduced_of_smooth_over_field p
  obtain ⟨e, he⟩ := exists_vanishing_iso_of_isClosed
    (⟨C, hC.isOpen⟩ : X.Opens) hC.isClosed
  have key : AlgebraicGeometry.Smooth
      ((e.hom ≫ Scheme.Opens.ι (⟨C, hC.isOpen⟩ : X.Opens)) ≫ p) := inferInstance
  rw [he] at key
  exact key

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

variable (S : EmbeddedSequenceData k Y hDimY)

def levelStructureMap (i : ℕ) : S.stageScheme i ⟶ Spec (CommRingCat.of k) :=
  S.blowupSequence.structureMap2 i ≫ S.ambientStructureMap

theorem levelStructureMap_eq (i : ℕ) :
    S.levelStructureMap i = S.blowupSequence.structureMap2 i ≫ S.ambientStructureMap := rfl

def strictStructureMap (i : ℕ) : S.strictSubscheme i ⟶ Spec (CommRingCat.of k) :=
  S.strictInclusion i ≫ S.levelStructureMap i

theorem strictStructureMap_eq (i : ℕ) :
    S.strictStructureMap i = S.strictInclusion i ≫ S.levelStructureMap i := rfl

theorem locallyOfFiniteType_levelStructureMap (i : ℕ) (hi : i ≤ S.length3) :
    AlgebraicGeometry.LocallyOfFiniteType (S.levelStructureMap i) := by
  have key : ∀ j : ℕ, j ≤ S.length3 →
      AlgebraicGeometry.LocallyOfFiniteType (S.blowupSequence.structureMap2 j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [BlowupSequence2.stage_map_zero]
      infer_instance
    | succ n ih =>
      intro hn
      have hft : AlgebraicGeometry.LocallyOfFiniteType (S.blowupSequence.structureMap2 n) :=
        ih (Nat.le_of_succ_le hn)
      have hno : AlgebraicGeometry.IsNoetherian (S.stageScheme n) :=
        S.isNoetherian_level n (Nat.le_of_succ_le hn)
      have hProper : AlgebraicGeometry.IsProper (S.blowupSequence.stepMap2 n) :=
        blowup_properness_holds (S.stageScheme n) (S.stageScheme (n + 1)) (S.blowupSequence.stepMap2 n)
          (S.centerAt2 n) (S.blowupSequence.step_center_spec n hn)
      have hLevelFiniteType : AlgebraicGeometry.LocallyOfFiniteType (S.blowupSequence.stepMap2 n) :=
        inferInstance
      rw [BlowupSequence2.stage_map_succ]
      infer_instance
  have := key i hi
  rw [S.levelStructureMap_eq i]
  infer_instance

theorem locallyOfFiniteType_strictStructureMap (i : ℕ) (hi : i ≤ S.length3) :
    AlgebraicGeometry.LocallyOfFiniteType (S.strictStructureMap i) := by
  have hFiniteType : AlgebraicGeometry.LocallyOfFiniteType (S.levelStructureMap i) :=
    S.locallyOfFiniteType_levelStructureMap i hi
  have hι : AlgebraicGeometry.LocallyOfFiniteType (S.strictInclusion i) := inferInstance
  rw [S.strictStructureMap_eq i]
  infer_instance

end EmbeddedSequenceData

end SchemeGeometry

end
