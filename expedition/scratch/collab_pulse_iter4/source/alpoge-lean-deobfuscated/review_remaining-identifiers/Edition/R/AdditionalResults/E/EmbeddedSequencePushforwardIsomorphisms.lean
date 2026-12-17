/- Reading edition
Packages compatible closed immersions of embedded blowup sequences and proves that they
induce commuting isomorphisms of strict transforms and transport center supports by direct
image.
-/

import Mathlib
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.B.BlowupSequenceComparisonRelations
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.S.StrictTransformClosedImmersionPushforward
import R.AdditionalResults.E.EmbeddedSequenceBlowupAssembly
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.E.EmbeddedSequenceStageMaps
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

def subschemeIsoOfIdealEq {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)

@[reassoc (attr := simp)]
theorem subscheme_iso_hom_comp_inclusion {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    (subschemeIsoOfIdealEq h).hom ≫ J.subschemeι = I.subschemeι := by
  subst h
  simp [subschemeIsoOfIdealEq]

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

structure EmbeddedSequencePushforward (S S' : EmbeddedSequenceData k Y hDimY) where
  baseMap2 : S.ambient2 ⟶ S'.ambient2
  locallyOfFiniteType2 : AlgebraicGeometry.IsClosedImmersion baseMap2
  embedding3 : S.emb ≫ baseMap2 = S'.emb
  lengthEq2 : S.length3 = S'.length3
  stageMap : ∀ i : ℕ, i ≤ S'.length3 → (S.stageScheme i ⟶ S'.stageScheme i)
  componentProperty :
    ∀ (i : ℕ) (hi : i ≤ S'.length3), AlgebraicGeometry.IsClosedImmersion (stageMap i hi)
  globalProperty :
    stageMap 0 (Nat.zero_le _) ≫ S'.blowupSequence.isoZero.hom =
      S.blowupSequence.isoZero.hom ≫ baseMap2
  componentMap :
    ∀ (i : ℕ) (hi : i < S'.length3),
      stageMap (i + 1) hi ≫ S'.stepMap3 i = S.stepMap3 i ≫ stageMap i hi.le
  componentEq :
    ∀ (i : ℕ) (hi : i < S'.length3),
      S'.centerAt2 i = pushforwardIdeal (stageMap i hi.le) (S.centerAt2 i)
  componentCompat :
    ∀ (i : ℕ) (hi : i < S'.length3),
      (stageMap (i + 1) hi).ker =
        strictTransformIdeal (S'.stepMap3 i) (S'.centerAt2 i) (stageMap i hi.le).ker

namespace EmbeddedSequencePushforward

section Basic

variable {S S' : EmbeddedSequenceData k Y hDimY}

instance baseMapIsClosedImmersion (P : EmbeddedSequencePushforward S S') :
    AlgebraicGeometry.IsClosedImmersion P.baseMap2 :=
  P.locallyOfFiniteType2

instance stageMapIsClosedImmersion (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i ≤ S'.length3) :
    AlgebraicGeometry.IsClosedImmersion (P.stageMap i hi) :=
  P.componentProperty i hi

theorem le_source_length_of_le_target_length (P : EmbeddedSequencePushforward S S') {i : ℕ} (hi : i ≤ S'.length3) : i ≤ S.length3 :=
  hi.trans_eq P.lengthEq2.symm

end Basic

section SchemeComparison2

variable (S S' : EmbeddedSequenceData k Y hDimY) (f : S.ambient2 ⟶ S'.ambient2)
  [AlgebraicGeometry.IsClosedImmersion f]

private theorem chosen_stage_isClosedImmersion
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) (i : ℕ) (hi : i ≤ S'.length3) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)

private theorem chosen_stage_zero_compat
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) :
    h.2.choose 0 ((Nat.zero_le S'.length3).trans_eq h.1.symm) ≫ S'.blowupSequence.isoZero.hom =
      S.blowupSequence.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1

private theorem chosen_stage_step_compat
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) (i : ℕ) (hi : i < S'.length3) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.stepMap3 i =
      S.stepMap3 i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)

private theorem chosen_stage_center_eq
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) (i : ℕ) (hi : i < S'.length3) :
    S'.centerAt2 i =
      pushforwardIdeal (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.centerAt2 i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)

private theorem chosen_stage_ker_strict_transform
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) (i : ℕ) (hi : i < S'.length3) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      strictTransformIdeal (S'.stepMap3 i) (S'.centerAt2 i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)

def ofSequencePushforward (hClosedEmbed : S.emb ≫ f = S'.emb)
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) : EmbeddedSequencePushforward S S' where
  baseMap2 := f
  locallyOfFiniteType2 := inferInstance
  embedding3 := hClosedEmbed
  lengthEq2 := h.1
  stageMap := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  componentProperty := fun i hi => chosen_stage_isClosedImmersion S S' f h i hi
  globalProperty := chosen_stage_zero_compat S S' f h
  componentMap := fun i hi => chosen_stage_step_compat S S' f h i hi
  componentEq := fun i hi => chosen_stage_center_eq S S' f h i hi
  componentCompat := fun i hi => chosen_stage_ker_strict_transform S S' f h i hi

theorem of_sequence_pushforward_baseMap (hClosedEmbed : S.emb ≫ f = S'.emb)
    (h : IsSequencePushforward f S.blowupSequence S'.blowupSequence) :
    (ofSequencePushforward S S' f hClosedEmbed h).baseMap2 = f := rfl

end SchemeComparison2

section SequenceAppend

variable {S S' : EmbeddedSequenceData k Y hDimY}

private theorem map_strict_ideal {T T' : EmbeddedSequenceData k Y hDimY}
    (P : EmbeddedSequencePushforward T T') (i : ℕ) :
    ∀ hi : i ≤ T'.length3, (T.strictIdeal i).map (P.stageMap i hi) = T'.strictIdeal i := by
  induction i with
  | zero =>
    intro hi
    have key : T.blowupSequence.isoZero.inv ≫ P.stageMap 0 hi
        = P.baseMap2 ≫ T'.blowupSequence.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.globalProperty, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.blowupSequence.isoZero.inv) ≫ P.stageMap 0 hi
        = T'.emb ≫ T'.blowupSequence.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.embedding3]
    rw [EmbeddedSequenceData.strictIdeal_zero, EmbeddedSequenceData.strictIdeal_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.length3 := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.stageScheme (n + 1)) :=
      T.isNoetherian_level (n + 1) (P.le_source_length_of_le_target_length hi)
    have : AlgebraicGeometry.IsNoetherian (T'.stageScheme (n + 1)) :=
      T'.isNoetherian_level (n + 1) hi
    have hsq : P.stageMap (n + 1) hi ≫ T'.stepMap3 n = T.stepMap3 n ≫ P.stageMap n hn.le :=
      P.componentMap n hn
    have hCenterMap : (T.centerAt2 n).map (P.stageMap n hn.le) = T'.centerAt2 n := by
      rw [map_eq_ker_subscheme_comp, P.componentEq n hn, pushforwardIdeal_eq_ker]
    have hKerEq14 : Scheme.Hom.ker (P.stageMap (n + 1) hi)
        = strictTransformIdeal (T'.stepMap3 n) ((T.centerAt2 n).map (P.stageMap n hn.le))
            (Scheme.Hom.ker (P.stageMap n hn.le)) := by
      rw [hCenterMap]
      exact P.componentCompat n hn
    have hBaseChange := map_strict_transform_ideal (P.stageMap n hn.le)
      (T.centerAt2 n) (T.strictIdeal n) (T.stepMap3 n) (T'.stepMap3 n)
      (P.stageMap (n + 1) hi) hsq hKerEq14
    rw [EmbeddedSequenceData.strictIdeal_succ, EmbeddedSequenceData.strictIdeal_succ, hBaseChange, ih hn.le, hCenterMap]

theorem exists_strict_subscheme_iso (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i ≤ S'.length3) :
    ∃ e : S.strictSubscheme i ≅ S'.strictSubscheme i,
      e.hom ≫ S'.strictInclusion i = S.strictInclusion i ≫ P.stageMap i hi := by
  have hStepSpec := map_strict_ideal P i hi
  have hA : Scheme.Hom.ker (S.strictInclusion i) = S.strictIdeal i := by
    rw [S.strictInclusion_eq]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.strictInclusion i) = S'.strictIdeal i := by
    rw [S'.strictInclusion_eq]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.strictInclusion i ≫ P.stageMap i hi) := inferInstance
  have hKerEq14 : Scheme.Hom.ker (S'.strictInclusion i) = Scheme.Hom.ker (S.strictInclusion i ≫ P.stageMap i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', hStepSpec]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.strictInclusion i)
    (S.strictInclusion i ≫ P.stageMap i hi) hKerEq14
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.strictInclusion i)
    (S.strictInclusion i ≫ P.stageMap i hi) (le_of_eq hKerEq14)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]

def strictSubschemeIso (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i ≤ S'.length3) :
    S.strictSubscheme i ≅ S'.strictSubscheme i :=
  (P.exists_strict_subscheme_iso i hi).choose

@[reassoc (attr := simp)]
theorem strict_iso_hom_comp_inclusion (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i ≤ S'.length3) :
    (P.strictSubschemeIso i hi).hom ≫ S'.strictInclusion i = S.strictInclusion i ≫ P.stageMap i hi :=
  (P.exists_strict_subscheme_iso i hi).choose_spec

@[reassoc]
theorem strict_iso_hom_comp_step (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    (P.strictSubschemeIso (i + 1) hi).hom ≫ S'.strictStep i =
      S.strictStep i ≫ (P.strictSubschemeIso i hi.le).hom := by
  have hmono : Mono (S'.strictInclusion i) := by
    rw [EmbeddedSequenceData.strictInclusion_eq]
    infer_instance
  rw [← cancel_mono (S'.strictInclusion i)]
  simp only [Category.assoc]
  rw [strict_iso_hom_comp_inclusion P i hi.le, EmbeddedSequenceData.strictStep_comm S' i, ← Category.assoc,
    strict_iso_hom_comp_inclusion P (i + 1) hi, Category.assoc, P.componentMap i hi,
    ← Category.assoc, ← EmbeddedSequenceData.strictStep_comm S i, Category.assoc]

theorem strict_iso_hom_comp_zero (P : EmbeddedSequencePushforward S S') :
    (P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ S'.strictZeroIso.hom = S.strictZeroIso.hom := by
  have key : ((P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ S'.strictZeroIso.hom) ≫ S'.emb
      = S.strictZeroIso.hom ≫ S'.emb := by
    calc ((P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ S'.strictZeroIso.hom) ≫ S'.emb
        = (P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ (S'.strictZeroIso.hom ≫ S'.emb) := by
          rw [Category.assoc]
      _ = (P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ (S'.strictInclusion 0 ≫ S'.blowupSequence.isoZero.hom) := by
          rw [S'.strictZeroIso_hom_emb]
      _ = ((P.strictSubschemeIso 0 (Nat.zero_le _)).hom ≫ S'.strictInclusion 0) ≫ S'.blowupSequence.isoZero.hom := by
          rw [Category.assoc]
      _ = (S.strictInclusion 0 ≫ P.stageMap 0 (Nat.zero_le _)) ≫ S'.blowupSequence.isoZero.hom := by
          rw [P.strict_iso_hom_comp_inclusion 0 (Nat.zero_le _)]
      _ = S.strictInclusion 0 ≫ (P.stageMap 0 (Nat.zero_le _) ≫ S'.blowupSequence.isoZero.hom) := by
          rw [Category.assoc]
      _ = S.strictInclusion 0 ≫ (S.blowupSequence.isoZero.hom ≫ P.baseMap2) := by
          rw [P.globalProperty]
      _ = (S.strictInclusion 0 ≫ S.blowupSequence.isoZero.hom) ≫ P.baseMap2 := by
          rw [Category.assoc]
      _ = (S.strictZeroIso.hom ≫ S.emb) ≫ P.baseMap2 := by
          rw [S.strictZeroIso_hom_emb]
      _ = S.strictZeroIso.hom ≫ (S.emb ≫ P.baseMap2) := by
          rw [Category.assoc]
      _ = S.strictZeroIso.hom ≫ S'.emb := by
          rw [P.embedding3]
  exact (cancel_mono S'.emb).mp key

private theorem range_subset_of_ker_le {U V W : Scheme.{u}} (f : U ⟶ W) (g : V ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (hle : Scheme.Hom.ker g ≤ Scheme.Hom.ker f) :
    Set.range ⇑f ⊆ Set.range ⇑g := by
  obtain ⟨e, he⟩ : ∃ e : U ⟶ V, e ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hle, by rw [IsClosedImmersion.lift_fac]⟩
  rintro y ⟨x, rfl⟩
  refine ⟨e.base x, ?_⟩
  have hx : ⇑(e ≫ g) x = ⇑f x := by rw [he]
  exact hx

private theorem ker_support_eq_range2 {U W : Scheme.{u}} (h : U ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion h] :
    ((Scheme.Hom.ker h).support : Set ↥W) = Set.range ⇑h := by
  have hKerEq14 : Scheme.Hom.ker ((Scheme.Hom.ker h).subschemeι) = Scheme.Hom.ker h :=
    Scheme.IdealSheafData.ker_subschemeι _
  have h1 : Set.range ⇑((Scheme.Hom.ker h).subschemeι)
      = ((Scheme.Hom.ker h).support : Set ↥W) :=
    Scheme.IdealSheafData.range_subschemeι _
  rw [← h1]
  exact Set.Subset.antisymm (range_subset_of_ker_le _ h (le_of_eq hKerEq14.symm))
    (range_subset_of_ker_le h _ (le_of_eq hKerEq14))

theorem center_support_eq_image (P : EmbeddedSequencePushforward S S') (i : ℕ) (hi : i < S'.length3) :
    ((S'.centerAt2 i).support : Set ↥(S'.stageScheme i)) =
      ⇑(P.stageMap i hi.le) '' ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
  have hStep := P.componentEq i hi
  rw [pushforwardIdeal_eq_ker] at hStep
  have hI : ((S.centerAt2 i).support : Set ↥(S.stageScheme i))
      = Set.range ⇑((S.centerAt2 i).subschemeι) := by
    have h2 := ker_support_eq_range2 ((S.centerAt2 i).subschemeι)
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h2
  have hcomp : ⇑((S.centerAt2 i).subschemeι ≫ P.stageMap i hi.le)
      = ⇑(P.stageMap i hi.le) ∘ ⇑((S.centerAt2 i).subschemeι) := rfl
  rw [hStep, ker_support_eq_range2, hI, hcomp, Set.range_comp]

end SequenceAppend

end EmbeddedSequencePushforward

end SchemeGeometry

end
