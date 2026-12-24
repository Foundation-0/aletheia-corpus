/- Reading edition
Builds composite maps between strict stages, total stages and accumulated dropped pieces
of an embedded sequence, proving composition, extensionality and compatibility identities
with the induced blowup sequence on the affine variety.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupsAndMorphismsOnSchemeCoproducts
import R.AdditionalResults.S.SequenceTowerTransitionIdentities
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.E.EmbeddedSequencesInduceIntrinsicBlowups
import R.AdditionalResults.A.AffineSpaceEmbeddingPrincipalization
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace SchemeGeometry

namespace EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

instance isClosedImmersion_emb_isoZero (S : EmbeddedSequenceData k Y hDimY) :
    AlgebraicGeometry.IsClosedImmersion (S.emb ≫ S.blowupSequence.isoZero.inv) :=
  inferInstance

def droppedToAccum (T : EmbeddedSequenceData k Y hDimY) (s : ℕ) :
    ∀ (i : ℕ), s < i → (T.droppedSubscheme s ⟶ T.droppedAccum i)
  | 0, h => absurd h (Nat.not_lt_zero s)
  | (i + 1), h =>
      if hs : s = i then
        eqToHom (congrArg T.droppedSubscheme hs) ≫
          (coprod.inr : T.droppedSubscheme i ⟶ T.droppedAccum i ⨿ T.droppedSubscheme i)
      else
        droppedToAccum T s i (by omega) ≫
          (coprod.inl : T.droppedAccum i ⟶ T.droppedAccum i ⨿ T.droppedSubscheme i)

variable (S : EmbeddedSequenceData k Y hDimY)

def strictTransition {a b : ℕ} (h : a ≤ b) : S.strictSubscheme b ⟶ S.strictSubscheme a :=
  Nat.leRec (motive := fun n _ => S.strictSubscheme n ⟶ S.strictSubscheme a)
    (𝟙 (S.strictSubscheme a)) (fun n _ f => S.strictStep n ≫ f) h

@[simp] theorem strictCompose_refl (a : ℕ) :
    S.strictTransition (le_refl a) = 𝟙 (S.strictSubscheme a) := by
  exact Nat.leRec_self ..

private theorem strictCompose_succ_aux (T : EmbeddedSequenceData k Y hDimY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.strictTransition h' = T.strictStep b ≫ T.strictTransition h := by
  exact Nat.leRec_succ ..

theorem strictCompose_inclusion {a b : ℕ} (h : a ≤ b) :
    S.strictTransition h ≫ S.strictInclusion a = S.strictInclusion b ≫ S.blowupSequence.dropUnit h := by
  induction b, h using Nat.le_induction with
  | base =>
      have e1 : S.strictTransition (Nat.le_refl a) = 𝟙 (S.strictSubscheme a) := by
        simp [EmbeddedSequenceData.strictTransition, Nat.leRec_self]
      have e2 : S.blowupSequence.dropUnit (Nat.le_refl a) = 𝟙 (S.blowupSequence.obj2 a) := by
        simp [BlowupSequence2.transition_eq_tower_map]
      simp only [e1, e2, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      have e1 : S.strictTransition (Nat.le_succ_of_le hb) = S.strictStep b ≫ S.strictTransition hb :=
        strictCompose_succ_aux S hb
      have e2 : S.blowupSequence.dropUnit (Nat.le_succ_of_le hb)
          = S.blowupSequence.stepMap2 b ≫ S.blowupSequence.dropUnit hb := by
        rw [BlowupSequence2.step_eq_transition]
        exact (BlowupSequence2.transition_comp S.blowupSequence hb (Nat.le_succ b)).symm
      have hComposeEq2 : S.strictStep b ≫ S.strictInclusion b
          = S.strictInclusion (b + 1) ≫ S.blowupSequence.stepMap2 b := S.strictStep_comm b
      rw [e1, e2, Category.assoc, ih, ← Category.assoc, hComposeEq2]
      simp only [Category.assoc]

theorem strict_transition_succ {a b : ℕ} (h : a ≤ b) :
    S.strictTransition (h.trans (Nat.le_succ b)) = S.strictStep b ≫ S.strictTransition h := by
  simp [strictTransition, Nat.leRec_succ, h]

theorem strictCompose_trans {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.strictTransition hbc ≫ S.strictTransition hab = S.strictTransition (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.strictSubscheme b ⟶ S.strictSubscheme b => f ≫ S.strictTransition hab)
        (S.strictCompose_refl b)).trans (Category.id_comp _)
  | succ n hOneLe12 ih =>
      rw [strictCompose_succ_aux S hOneLe12, strictCompose_succ_aux S (hab.trans hOneLe12),
        Category.assoc, ih]

private theorem exists_iso_coprod_initial {A B : Scheme.{u}} (hB : IsInitial B) :
    ∃ u : A ≅ A ⨿ B, u.hom = (coprod.inl : A ⟶ A ⨿ B) := by
  refine ⟨⟨(coprod.inl : A ⟶ A ⨿ B), coprod.desc (𝟙 A) (hB.to A),
    coprod.inl_desc (𝟙 A) (hB.to A), ?_⟩, rfl⟩
  refine coprod.hom_ext ?_ (hB.hom_ext _ _)
  calc (coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A) ≫ (coprod.inl : A ⟶ A ⨿ B)
      = ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc (𝟙 A) (hB.to A)) ≫
          (coprod.inl : A ⟶ A ⨿ B) := (Category.assoc _ _ _).symm
    _ = 𝟙 A ≫ (coprod.inl : A ⟶ A ⨿ B) :=
        congrArg (fun t => t ≫ (coprod.inl : A ⟶ A ⨿ B)) (coprod.inl_desc (𝟙 A) (hB.to A))
    _ = (coprod.inl : A ⟶ A ⨿ B) := Category.id_comp _
    _ = (coprod.inl : A ⟶ A ⨿ B) ≫ 𝟙 (A ⨿ B) := (Category.comp_id _).symm

private theorem exists_iso_of_coprod_initial {A B Z : Scheme.{u}} (hB : IsInitial B)
    (w : A ⨿ B ≅ Z) :
    ∃ e : A ≅ Z, e.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom := by
  obtain ⟨u, hu⟩ := exists_iso_coprod_initial (A := A) (B := B) hB
  refine ⟨u ≪≫ w, ?_⟩
  show u.hom ≫ w.hom = (coprod.inl : A ⟶ A ⨿ B) ≫ w.hom
  exact congrArg (fun t => t ≫ w.hom) hu

private theorem comp_inv_hom_assoc {A B C D E : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (h : C ⟶ E) (i : D ≅ E) :
    (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom = (f ≫ g) ≫ h := by
  calc (f ≫ g ≫ (h ≫ i.inv)) ≫ i.hom
      = f ≫ ((g ≫ (h ≫ i.inv)) ≫ i.hom) := Category.assoc _ _ _
    _ = f ≫ (g ≫ ((h ≫ i.inv) ≫ i.hom)) :=
        congrArg (fun t => f ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ (i.inv ≫ i.hom))) :=
        congrArg (fun t => f ≫ g ≫ t) (Category.assoc _ _ _)
    _ = f ≫ (g ≫ (h ≫ 𝟙 E)) :=
        congrArg (fun t : E ⟶ E => f ≫ g ≫ h ≫ t) i.inv_hom_id
    _ = f ≫ (g ≫ h) := congrArg (fun t : C ⟶ E => f ≫ g ≫ t) (Category.comp_id h)
    _ = (f ≫ g) ≫ h := (Category.assoc _ _ _).symm

theorem exists_strictZero_iso :
    ∃ e : S.strictSubscheme 0 ≅ Y, e.hom ≫ S.emb = S.strictInclusion 0 ≫ S.blowupSequence.isoZero.hom := by
  obtain ⟨e, he⟩ := exists_iso_of_coprod_initial (A := S.strictSubscheme 0)
    (B := S.droppedAccum 0) (Z := Y) initialIsInitial S.totalStageZeroIso
  refine ⟨e, ?_⟩
  calc e.hom ≫ S.emb
      = ((coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom) ≫ S.emb :=
        congrArg (fun t => t ≫ S.emb) he
    _ = ((coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom ≫
          (S.emb ≫ S.blowupSequence.isoZero.inv)) ≫ S.blowupSequence.isoZero.hom :=
        (comp_inv_hom_assoc (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0)
          S.totalStageZeroIso.hom S.emb S.blowupSequence.isoZero).symm
    _ = S.strictInclusion 0 ≫ S.blowupSequence.isoZero.hom :=
        congrArg (fun t => t ≫ S.blowupSequence.isoZero.hom) S.totalStageZeroIso_spec

def strictZeroIso : S.strictSubscheme 0 ≅ Y := S.exists_strictZero_iso.choose

theorem strictZeroIso_hom_emb :
    S.strictZeroIso.hom ≫ S.emb = S.strictInclusion 0 ≫ S.blowupSequence.isoZero.hom :=
  S.exists_strictZero_iso.choose_spec

theorem strictZeroIso_inv_inclusion :
    S.strictZeroIso.inv ≫ S.strictInclusion 0 = S.emb ≫ S.blowupSequence.isoZero.inv := by
  have h : S.strictZeroIso.hom ≫ S.emb = S.strictInclusion 0 ≫ S.blowupSequence.isoZero.hom :=
    S.strictZeroIso_hom_emb
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem totalStageZeroIso_inv_eq :
    S.totalStageZeroIso.inv =
      S.strictZeroIso.inv ≫ (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) := by
  have h2 : S.strictZeroIso.hom ≫ (S.emb ≫ S.blowupSequence.isoZero.inv) = S.strictInclusion 0 := by
    rw [← Category.assoc, S.strictZeroIso_hom_emb, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h3 : (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom =
      S.strictZeroIso.hom := by
    refine (cancel_mono (S.emb ≫ S.blowupSequence.isoZero.inv)).mp ?_
    rw [Category.assoc, S.totalStageZeroIso_spec, h2]
  refine (cancel_mono S.totalStageZeroIso.hom).mp ?_
  rw [Iso.inv_hom_id, Category.assoc, h3, Iso.inv_hom_id]

theorem inl_totalStageZeroIso_hom :
    (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom =
      S.strictZeroIso.hom := by
  have h : S.strictZeroIso.hom ≫ S.totalStageZeroIso.inv =
      (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) := by
    rw [S.totalStageZeroIso_inv_eq, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rw [← h, Category.assoc, Iso.inv_hom_id, Category.comp_id]

def strictToY (i : ℕ) : S.strictSubscheme i ⟶ Y :=
  S.strictTransition (Nat.zero_le i) ≫ S.strictZeroIso.hom

theorem strictToY_emb (i : ℕ) :
    S.strictToY i ≫ S.emb = S.strictInclusion i ≫ S.blowupSequence.structureMap2 i := by
  have h1 : S.strictToY i = S.strictTransition (Nat.zero_le i) ≫ S.strictZeroIso.hom := rfl
  have h2 : S.blowupSequence.structureMap2 i
      = S.blowupSequence.dropUnit (Nat.zero_le i) ≫ S.blowupSequence.isoZero.hom :=
    BlowupSequence2.stage_map_eq_transition_comp_iso S.blowupSequence i
  rw [h1, Category.assoc, S.strictZeroIso_hom_emb, ← Category.assoc,
    S.strictCompose_inclusion (Nat.zero_le i), Category.assoc, h2]

theorem strictToY_zero : S.strictToY 0 = S.strictZeroIso.hom := by
  have h : S.strictTransition (Nat.zero_le 0) = 𝟙 (S.strictSubscheme 0) := S.strictCompose_refl 0
  show S.strictTransition (Nat.zero_le 0) ≫ S.strictZeroIso.hom = S.strictZeroIso.hom
  rw [h, Category.id_comp]

theorem strictToY_succ (i : ℕ) :
    S.strictToY (i + 1) = S.strictStep i ≫ S.strictToY i := by
  have h : S.strictTransition (Nat.zero_le (i + 1)) = S.strictStep i ≫ S.strictTransition (Nat.zero_le i) :=
    strictCompose_succ_aux S (Nat.zero_le i)
  show S.strictTransition (Nat.zero_le (i + 1)) ≫ S.strictZeroIso.hom
      = S.strictStep i ≫ (S.strictTransition (Nat.zero_le i) ≫ S.strictZeroIso.hom)
  rw [h, Category.assoc]

theorem strictCompose_strictToY {a b : ℕ} (h : a ≤ b) :
    S.strictTransition h ≫ S.strictToY a = S.strictToY b := by
  calc S.strictTransition h ≫ S.strictToY a
      = (S.strictTransition h ≫ S.strictTransition (Nat.zero_le a)) ≫ S.strictZeroIso.hom :=
        (Category.assoc _ _ _).symm
    _ = S.strictTransition (Nat.zero_le b) ≫ S.strictZeroIso.hom :=
        congrArg (fun t : S.strictSubscheme b ⟶ S.strictSubscheme 0 => t ≫ S.strictZeroIso.hom)
          (S.strictCompose_trans (Nat.zero_le a) h)
    _ = S.strictToY b := rfl

def accumInl (i : ℕ) : S.droppedAccum i ⟶ S.droppedAccum (i + 1) :=
  (coprod.inl : S.droppedAccum i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i)

theorem accumInl_eq (i : ℕ) :
    S.accumInl i = (coprod.inl : S.droppedAccum i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i) :=
  rfl

theorem accumInl_totalStep2 (i : ℕ) :
    S.accumInl i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i =
      (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) :=
  S.inrInl_comp_totalStep i

theorem accumInl_totalStep_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalStage i ⟶ T) :
    S.accumInl i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i ≫ g =
      (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫ g := by
  have h : S.accumInl i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
      S.totalStep i = (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) :=
    S.accumInl_totalStep2 i
  calc S.accumInl i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i ≫ g
      = (S.accumInl i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
          S.totalStep i) ≫ g := by simp only [Category.assoc]
    _ = (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫ g := by rw [h]

def accumInr (i : ℕ) : S.droppedSubscheme i ⟶ S.droppedAccum (i + 1) :=
  (coprod.inr : S.droppedSubscheme i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i)

theorem accumInr_eq (i : ℕ) :
    S.accumInr i = (coprod.inr : S.droppedSubscheme i ⟶ S.droppedAccum i ⨿ S.droppedSubscheme i) :=
  rfl

theorem accumInr_totalStep2 (i : ℕ) :
    S.accumInr i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i =
      S.droppedInclusion i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) :=
  S.inrInr_comp_totalStep i

theorem accumInr_totalStep_assoc (i : ℕ) {T : Scheme.{u}}
    (g : S.totalStage i ⟶ T) :
    S.accumInr i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i ≫ g =
      S.droppedInclusion i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ g := by
  have h : S.accumInr i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
      S.totalStep i = S.droppedInclusion i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) :=
    S.accumInr_totalStep2 i
  calc S.accumInr i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
        S.totalStep i ≫ g
      = (S.accumInr i ≫ (coprod.inr : S.droppedAccum (i + 1) ⟶ S.totalStage (i + 1)) ≫
          S.totalStep i) ≫ g := by simp only [Category.assoc]
    _ = (S.droppedInclusion i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i)) ≫ g := by rw [h]
    _ = S.droppedInclusion i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ g :=
        Category.assoc _ _ _

theorem accum_succ_hom_ext (i : ℕ) {T : Scheme.{u}}
    {f g : S.droppedAccum (i + 1) ⟶ T}
    (hl : S.accumInl i ≫ f = S.accumInl i ≫ g)
    (hr : S.accumInr i ≫ f = S.accumInr i ≫ g) : f = g := by
  refine coprod.hom_ext ?_ ?_
  · exact hl
  · exact hr

theorem droppedToAccum_succ (s i : ℕ) (h : s < i) :
    S.droppedToAccum s (i + 1) (Nat.lt_succ_of_lt h) = S.droppedToAccum s i h ≫ S.accumInl i := by
  have hNe : ¬ (s = i) := by omega
  exact dif_neg hNe

theorem droppedToAccum_self (i : ℕ) :
    S.droppedToAccum i (i + 1) (Nat.lt_succ_self i) = S.accumInr i := by
  rw [droppedToAccum]
  simp [accumInr_eq]

private theorem accum_hom_ext_aux (W : EmbeddedSequenceData k Y hDimY) :
    ∀ (i : ℕ) (Z : Scheme.{u}) (f g : W.droppedAccum i ⟶ Z),
      (∀ s (hs : s < i), W.droppedToAccum s i hs ≫ f = W.droppedToAccum s i hs ≫ g) → f = g := by
  intro i
  induction i with
  | zero =>
      intro Z f g _
      have hI : IsInitial (W.droppedAccum 0) := initialIsInitial
      exact hI.hom_ext f g
  | succ i ih =>
      intro Z f g hf
      refine W.accum_succ_hom_ext i ?_ ?_
      · refine ih Z (W.accumInl i ≫ f) (W.accumInl i ≫ g) ?_
        intro s hs
        have h := hf s (Nat.lt_succ_of_lt hs)
        rw [W.droppedToAccum_succ s i hs] at h
        simp only [Category.assoc] at h
        exact h
      · have h := hf i (Nat.lt_succ_self i)
        rw [W.droppedToAccum_self i] at h
        exact h

theorem accum_hom_ext (i : ℕ) {T : Scheme.{u}} {f g : S.droppedAccum i ⟶ T}
    (hf : ∀ s (hs : s < i), S.droppedToAccum s i hs ≫ f = S.droppedToAccum s i hs ≫ g) : f = g :=
  accum_hom_ext_aux S i T f g hf

theorem inl_totalStep (i : ℕ) :
    (coprod.inl : S.strictSubscheme (i + 1) ⟶ S.totalStage (i + 1)) ≫ S.totalStep i =
      S.strictStep i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) :=
  S.inl_comp_totalStep i

theorem inl_totalStep_assoc2 (i : ℕ) {T : Scheme.{u}} (g : S.totalStage i ⟶ T) :
    (coprod.inl : S.strictSubscheme (i + 1) ⟶ S.totalStage (i + 1)) ≫ S.totalStep i ≫ g =
      S.strictStep i ≫ (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ g := by
  rw [← Category.assoc, S.inl_comp_totalStep i, Category.assoc]

def totalCompose {a b : ℕ} (h : a ≤ b) : S.totalStage b ⟶ S.totalStage a :=
  Nat.leRec (motive := fun n _ => S.totalStage n ⟶ S.totalStage a)
    (𝟙 (S.totalStage a)) (fun n _ f => S.totalStep n ≫ f) h

@[simp] theorem totalCompose_refl (a : ℕ) :
    S.totalCompose (le_refl a) = 𝟙 (S.totalStage a) := by
  exact Nat.leRec_self ..

theorem totalCompose_succ {a b : ℕ} (h : a ≤ b) :
    S.totalCompose (h.trans (Nat.le_succ b)) = S.totalStep b ≫ S.totalCompose h := by
  simp [totalCompose, Nat.leRec_succ, h]

private theorem totalCompose_succ_aux (T : EmbeddedSequenceData k Y hDimY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.totalCompose h' = T.totalStep b ≫ T.totalCompose h := by
  exact Nat.leRec_succ ..

theorem totalCompose_trans {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    S.totalCompose hbc ≫ S.totalCompose hab = S.totalCompose (hab.trans hbc) := by
  induction c, hbc using Nat.le_induction with
  | base =>
      exact (congrArg
        (fun f : S.totalStage b ⟶ S.totalStage b => f ≫ S.totalCompose hab)
        (S.totalCompose_refl b)).trans (Category.id_comp _)
  | succ n hOneLe12 ih =>
      rw [totalCompose_succ_aux S hOneLe12, totalCompose_succ_aux S (hab.trans hOneLe12),
        Category.assoc, ih]

theorem inl_totalCompose {a b : ℕ} (h : a ≤ b) :
    (coprod.inl : S.strictSubscheme b ⟶ S.totalStage b) ≫ S.totalCompose h =
      S.strictTransition h ≫ (coprod.inl : S.strictSubscheme a ⟶ S.totalStage a) := by
  induction b, h using Nat.le_induction with
  | base =>
      rw [S.totalCompose_refl a, S.strictCompose_refl a, Category.comp_id, Category.id_comp]
  | succ b hb ih =>
      rw [totalCompose_succ_aux S hb, strictCompose_succ_aux S hb,
        ← Category.assoc, S.inl_totalStep b, Category.assoc, ih]
      simp only [Category.assoc]

private theorem droppedToAccum_totalCompose_aux (W : EmbeddedSequenceData k Y hDimY) :
    ∀ (b a s : ℕ) (hab : a ≤ b) (hALeS : a ≤ s) (hSLtB : s < b),
      W.droppedToAccum s b hSLtB ≫ (coprod.inr : W.droppedAccum b ⟶ W.totalStage b) ≫ W.totalCompose hab =
        W.droppedInclusion s ≫ W.strictTransition hALeS ≫ (coprod.inl : W.strictSubscheme a ⟶ W.totalStage a) := by
  intro b
  induction b with
  | zero => exact fun a s _ _ hSLtB => absurd hSLtB (Nat.not_lt_zero s)
  | succ b ih =>
      intro a s hab hALeS hSLtB
      by_cases h : s = b
      · subst h
        have hd : W.totalCompose hab = W.totalStep s ≫ W.totalCompose hALeS := W.totalCompose_succ hALeS
        have hStepEq : W.droppedToAccum s (s + 1) hSLtB = W.accumInr s := W.droppedToAccum_self s
        rw [hStepEq, hd, W.accumInr_totalStep_assoc s (W.totalCompose hALeS),
          W.inl_totalCompose hALeS]
      · have hsLt : s < b := lt_of_le_of_ne (Nat.lt_succ_iff.mp hSLtB) h
        have hab' : a ≤ b := hALeS.trans hsLt.le
        have hd : W.totalCompose hab = W.totalStep b ≫ W.totalCompose hab' := W.totalCompose_succ hab'
        have hf : W.droppedToAccum s (b + 1) hSLtB = W.droppedToAccum s b hsLt ≫ W.accumInl b :=
          W.droppedToAccum_succ s b hsLt
        rw [hf, hd, Category.assoc,
          W.accumInl_totalStep_assoc b (W.totalCompose hab')]
        exact ih a s hab' hALeS hsLt

theorem droppedToAccum_totalCompose {a b s : ℕ} (hab : a ≤ b) (hALeS : a ≤ s) (hSLtB : s < b) :
    S.droppedToAccum s b hSLtB ≫ (coprod.inr : S.droppedAccum b ⟶ S.totalStage b) ≫ S.totalCompose hab =
      S.droppedInclusion s ≫ S.strictTransition hALeS ≫ (coprod.inl : S.strictSubscheme a ⟶ S.totalStage a) :=
  droppedToAccum_totalCompose_aux S b a s hab hALeS hSLtB

def accumCompose {a b : ℕ} (h : a ≤ b) : S.droppedAccum a ⟶ S.droppedAccum b :=
  Nat.leRec (motive := fun n _ => S.droppedAccum a ⟶ S.droppedAccum n)
    (𝟙 (S.droppedAccum a)) (fun n _ f => f ≫ S.accumInl n) h

@[simp] theorem accumCompose_refl (a : ℕ) :
    S.accumCompose (le_refl a) = 𝟙 (S.droppedAccum a) := by
  exact Nat.leRec_self ..

theorem accumCompose_succ {a b : ℕ} (h : a ≤ b) :
    S.accumCompose (h.trans (Nat.le_succ b)) = S.accumCompose h ≫ S.accumInl b := by
  exact Nat.leRec_succ ..

private theorem accumCompose_succ_aux (T : EmbeddedSequenceData k Y hDimY) {a b : ℕ} (h : a ≤ b)
    {h' : a ≤ b + 1} :
    T.accumCompose h' = T.accumCompose h ≫ T.accumInl b := by
  exact Nat.leRec_succ ..

theorem droppedToAccum_accumCompose {s a b : ℕ} (hsa : s < a) (hab : a ≤ b) :
    S.droppedToAccum s a hsa ≫ S.accumCompose hab = S.droppedToAccum s b (lt_of_lt_of_le hsa hab) := by
  induction b, hab using Nat.le_induction with
  | base =>
      exact Eq.trans
        (congrArg (fun t : S.droppedAccum a ⟶ S.droppedAccum a => S.droppedToAccum s a hsa ≫ t)
          (S.accumCompose_refl a))
        (Category.comp_id _)
  | succ b hb ih =>
      have h1 : S.accumCompose (Nat.le_succ_of_le hb) = S.accumCompose hb ≫ S.accumInl b :=
        accumCompose_succ_aux S hb
      calc S.droppedToAccum s a hsa ≫ S.accumCompose (Nat.le_succ_of_le hb)
          = S.droppedToAccum s a hsa ≫ (S.accumCompose hb ≫ S.accumInl b) :=
            congrArg
              (fun t : S.droppedAccum a ⟶ S.droppedAccum (b + 1) => S.droppedToAccum s a hsa ≫ t) h1
        _ = (S.droppedToAccum s a hsa ≫ S.accumCompose hb) ≫ S.accumInl b :=
            (Category.assoc _ _ _).symm
        _ = S.droppedToAccum s b (lt_of_lt_of_le hsa hb) ≫ S.accumInl b :=
            congrArg (fun t : S.droppedSubscheme s ⟶ S.droppedAccum b => t ≫ S.accumInl b) ih
        _ = S.droppedToAccum s (b + 1) (lt_of_lt_of_le hsa (Nat.le_succ_of_le hb)) :=
            (S.droppedToAccum_succ s b (lt_of_lt_of_le hsa hb)).symm

theorem accumCompose_inr_totalCompose {a b : ℕ} (hab : a ≤ b) :
    S.accumCompose hab ≫ (coprod.inr : S.droppedAccum b ⟶ S.totalStage b) ≫ S.totalCompose hab =
      (coprod.inr : S.droppedAccum a ⟶ S.totalStage a) := by
  induction b, hab using Nat.le_induction with
  | base =>
      rw [S.accumCompose_refl a, S.totalCompose_refl a, Category.id_comp, Category.comp_id]
  | succ b hb ih =>
      rw [accumCompose_succ_aux S hb, totalCompose_succ_aux S hb, Category.assoc,
        S.accumInl_totalStep_assoc b (S.totalCompose hb), ih]

theorem centerOnStrict_le_closureCenter (i : ℕ) :
    S.centerOnStrict i ≤ S.closureCenterIdeal i := by
  have h : S.closureCenterIdeal i =
      ((S.centerOnStrict i).comap (S.keptOpen i).ι).map (S.keptOpen i).ι := rfl
  rw [h]
  exact Scheme.IdealSheafData.le_map_iff_comap_le.mpr le_rfl

private theorem comp_base_apply3 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (x : ↥A) : ⇑(f ≫ g).base x = ⇑g.base (⇑f.base x) := rfl

theorem closureCenter_support_subset (i : ℕ) :
    ((S.closureCenterIdeal i).support : Set ↥(S.strictSubscheme i)) ⊆
      ⇑(S.strictInclusion i).base ⁻¹' ((S.centerAt2 i).support : Set ↥(S.stageScheme i)) := by
  have h1 : (S.centerAt2 i).comap (S.strictInclusion i) ≤ S.closureCenterIdeal i :=
    S.centerOnStrict_le_closureCenter i
  have h2 : S.centerAt2 i ≤ (S.closureCenterIdeal i).map (S.strictInclusion i) :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr h1
  have hu : (S.closureCenterIdeal i).subschemeMap (S.centerAt2 i) (S.strictInclusion i) h2 ≫
        (S.centerAt2 i).subschemeι =
      (S.closureCenterIdeal i).subschemeι ≫ S.strictInclusion i :=
    Scheme.IdealSheafData.subschemeMap_subschemeι ..
  intro x hx
  rw [← Scheme.IdealSheafData.range_subschemeι] at hx
  obtain ⟨z, rfl⟩ := hx
  have key : ⇑((S.closureCenterIdeal i).subschemeMap (S.centerAt2 i) (S.strictInclusion i) h2 ≫
        (S.centerAt2 i).subschemeι).base z =
      ⇑((S.closureCenterIdeal i).subschemeι ≫ S.strictInclusion i).base z := by
    rw [hu]
  rw [comp_base_apply3, comp_base_apply3] at key
  rw [← Scheme.IdealSheafData.range_subschemeι]
  exact ⟨_, key⟩

end EmbeddedSequenceData

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {hDimY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType hDimY]

theorem inducedSequence_step (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) (i : ℕ) :
    (S.inducedSequence h).stepMap2 i = S.totalStep i := by
  have h1 : (S.inducedSequence h).stepMap2 i = (S.inducedSequence h).dropUnit (Nat.le_succ i) :=
    BlowupSequence2.step_eq_transition (S.inducedSequence h) i
  have h2 : (S.inducedSequence h).dropUnit (Nat.le_succ i)
      = (S.inducedSequence h).expTower.map (homOfLE (Nat.le_succ i)).op :=
    BlowupSequence2.transition_eq_tower_map (S.inducedSequence h) (Nat.le_succ i)
  rw [h1, h2]
  exact S.totalTower_map_succ i

theorem inducedSequence_compose (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) {a b : ℕ}
    (hab : a ≤ b) : (S.inducedSequence h).dropUnit hab = S.totalCompose hab := by
  induction b, hab using Nat.le_induction with
  | base =>
      have h1 : (S.inducedSequence h).dropUnit (Nat.le_refl a) = 𝟙 ((S.inducedSequence h).expTower.obj (op a)) :=
        (BlowupSequence2.transition_eq_tower_map (S.inducedSequence h) (Nat.le_refl a)).trans
          ((S.inducedSequence h).expTower.map_id (op a))
      exact h1.trans (S.totalCompose_refl a).symm
  | succ b hb ih =>
      have e1 : (S.inducedSequence h).dropUnit (hb.trans (Nat.le_succ b))
          = (S.inducedSequence h).dropUnit (Nat.le_succ b) ≫ (S.inducedSequence h).dropUnit hb :=
        (BlowupSequence2.transition_comp (S.inducedSequence h) hb (Nat.le_succ b)).symm
      have e2 : (S.inducedSequence h).dropUnit (Nat.le_succ b) = S.totalStep b :=
        (BlowupSequence2.step_eq_transition (S.inducedSequence h) b).symm.trans (inducedSequence_step S h b)
      have hComposeEq2 : S.totalCompose (hb.trans (Nat.le_succ b)) = S.totalStep b ≫ S.totalCompose hb :=
        S.totalCompose_succ hb
      have hDropComp : (S.inducedSequence h).dropUnit (Nat.le_succ b) ≫ (S.inducedSequence h).dropUnit hb
          = S.totalStep b ≫ S.totalCompose hb := by
        rw [e2, ih]
        exact rfl
      exact (e1.trans hDropComp).trans hComposeEq2.symm

theorem droppedToAccum_inducedMap (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups)
    (s i : ℕ) (hs : s < i) :
    S.droppedToAccum s i hs ≫ (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫
        (S.inducedSequence h).structureMap2 i =
      S.droppedInclusion s ≫ S.strictToY s := by
  have hDropEq : (S.inducedSequence h).dropUnit (Nat.zero_le i) = S.totalCompose (Nat.zero_le i) :=
    inducedSequence_compose S h (Nat.zero_le i)
  have hStructEq : (S.inducedSequence h).structureMap2 i
      = S.totalCompose (Nat.zero_le i) ≫ S.totalStageZeroIso.hom :=
    Eq.trans (BlowupSequence2.stage_map_eq_transition_comp_iso (S.inducedSequence h) i)
      (congrArg (fun t : S.totalStage i ⟶ S.totalStage 0 => t ≫ S.totalStageZeroIso.hom) hDropEq)
  have hCompat := S.droppedToAccum_totalCompose (Nat.zero_le i) (Nat.zero_le s) hs
  calc S.droppedToAccum s i hs ≫ (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫
        (S.inducedSequence h).structureMap2 i
      = (S.droppedToAccum s i hs ≫ (coprod.inr : S.droppedAccum i ⟶ S.totalStage i) ≫
          S.totalCompose (Nat.zero_le i)) ≫ S.totalStageZeroIso.hom := by
        rw [hStructEq]; simp only [Category.assoc]
    _ = (S.droppedInclusion s ≫ S.strictTransition (Nat.zero_le s) ≫
          (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0)) ≫ S.totalStageZeroIso.hom := by
        rw [hCompat]
    _ = S.droppedInclusion s ≫ S.strictTransition (Nat.zero_le s) ≫
          ((coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom) := by
        simp only [Category.assoc]
    _ = S.droppedInclusion s ≫ S.strictTransition (Nat.zero_le s) ≫ S.strictZeroIso.hom := by
        rw [S.inl_totalStageZeroIso_hom]
    _ = S.droppedInclusion s ≫ S.strictToY s := rfl

theorem inl_inducedMap (S : EmbeddedSequenceData k Y hDimY) (h : S.totalStepsAreBlowups) (i : ℕ) :
    (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ (S.inducedSequence h).structureMap2 i =
      S.strictToY i := by
  have hDropEq : (S.inducedSequence h).dropUnit (Nat.zero_le i) = S.totalCompose (Nat.zero_le i) :=
    inducedSequence_compose S h (Nat.zero_le i)
  have hStructEq : (S.inducedSequence h).structureMap2 i
      = S.totalCompose (Nat.zero_le i) ≫ S.totalStageZeroIso.hom :=
    Eq.trans (BlowupSequence2.stage_map_eq_transition_comp_iso (S.inducedSequence h) i)
      (congrArg (fun t : S.totalStage i ⟶ S.totalStage 0 => t ≫ S.totalStageZeroIso.hom) hDropEq)
  calc (coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ (S.inducedSequence h).structureMap2 i
      = ((coprod.inl : S.strictSubscheme i ⟶ S.totalStage i) ≫ S.totalCompose (Nat.zero_le i)) ≫
          S.totalStageZeroIso.hom := by
        rw [hStructEq]; simp only [Category.assoc]
    _ = (S.strictTransition (Nat.zero_le i) ≫ (coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0)) ≫
          S.totalStageZeroIso.hom := by
        rw [S.inl_totalCompose (Nat.zero_le i)]
    _ = S.strictTransition (Nat.zero_le i) ≫
          ((coprod.inl : S.strictSubscheme 0 ⟶ S.totalStage 0) ≫ S.totalStageZeroIso.hom) :=
        Category.assoc _ _ _
    _ = S.strictTransition (Nat.zero_le i) ≫ S.strictZeroIso.hom := by
        rw [S.inl_totalStageZeroIso_hom]
    _ = S.strictToY i := rfl

end SchemeGeometry

end
