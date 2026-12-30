module

public import AbcConjecture.Foundations.Places.DegreeExistence.InvariantDegree.Elements

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.InvariantDegree
open Arith

structure Obj (A : Arith) : Type 1 where
  ι : Type
  [fin : Fintype ι]
  S : A.M.Sub ι
  word : A.Word S
attribute [instance] Obj.fin

variable {A : Arith} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

instance (A : Arith) : Setoid (Obj A) where
  r x y := ∃ e : x.ι ≃ y.ι, perm e x.S = y.S
  iseqv := {
    refl := fun x => ⟨.refl _, perm_refl _⟩
    symm := fun ⟨e, h⟩ => ⟨e.symm, by rw [← h, perm_trans, e.self_trans_symm, perm_refl]⟩
    trans := fun ⟨e, h⟩ ⟨f, h'⟩ => ⟨e.trans f, by rw [← perm_trans, h, h']⟩ }

def Iso (A : Arith) : Type 1 := Quotient (inferInstance : Setoid (Obj A))

def cls (S : A.M.Sub ι) (h : A.Word S) : Iso A := Quotient.mk _ ⟨ι, S, h⟩

theorem cls_eq_iff {S : A.M.Sub ι} {S' : A.M.Sub κ} {h h'} : cls S h = cls S' h' ↔ ∃ e : ι ≃ κ, perm e S = S' :=
  Quotient.eq

theorem cls_perm (e : ι ≃ κ) {S : A.M.Sub ι} (h : A.Word S) (h') : cls (perm e S) h' = cls S h :=
  (cls_eq_iff.2 ⟨e, rfl⟩).symm

theorem cls_congr {S S' : A.M.Sub ι} (e : S = S') (h h') : cls S h = cls S' h' := by subst e; rfl

@[elab_as_elim]
theorem Iso.ind {P : Iso A → Prop} (h : ∀ (ι : Type) [Fintype ι] (S : A.M.Sub ι) (h : A.Word S), P (cls S h))
    (a : Iso A) : P a := Quotient.ind (fun x => h x.ι x.S x.word) a

theorem directSum_equiv_of_equiv ⦃x x' : Obj A⦄ (h : x ≈ x') ⦃y y' : Obj A⦄ (h' : y ≈ y') :
    (⟨_, subDirectSum x.S y.S, word_osum_of_word x.word y.word⟩ : Obj A) ≈ ⟨_, subDirectSum x'.S y'.S, word_osum_of_word x'.word y'.word⟩ := by
  obtain ⟨e, h⟩ := h
  obtain ⟨f, h'⟩ := h'
  exact ⟨e.sumCongr f, by rw [perm_sumCongr, h, h']⟩

instance : Add (Iso A) := ⟨Quotient.map₂ (fun x y => ⟨_, subDirectSum x.S y.S, word_osum_of_word x.word y.word⟩) directSum_equiv_of_equiv⟩
instance : Zero (Iso A) := ⟨cls (⊥ : A.M.Sub Empty) word_bot⟩

theorem class_directSum_eq_add {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Word S) (h' : A.Word S') (h'') :
    cls (subDirectSum S S') h'' = cls S h + cls S' h' := rfl

theorem Iso.add_comm (a b : Iso A) : a + b = b + a := by
  induction a using Iso.ind
  induction b using Iso.ind
  exact cls_eq_iff.2 ⟨_, perm_sumComm _ _⟩

theorem Iso.add_assoc (a b c : Iso A) : a + b + c = a + (b + c) := by
  induction a using Iso.ind
  induction b using Iso.ind
  induction c using Iso.ind
  exact cls_eq_iff.2 ⟨_, perm_sumAssoc _ _ _⟩

theorem cls_add_of_isEmpty [IsEmpty ι] {S : A.M.Sub ι} (h : A.Word S) (a : Iso A) : cls S h + a = a := by
  induction a using Iso.ind
  exact cls_eq_iff.2 ⟨_, perm_emptySum _ _⟩

instance : AddCommMonoid (Iso A) where
  add_assoc := Iso.add_assoc
  add_comm := Iso.add_comm
  zero_add := cls_add_of_isEmpty _
  add_zero a := (Iso.add_comm a 0).trans (cls_add_of_isEmpty _ a)
  nsmul := nsmulRec

theorem cls_of_isEmpty [IsEmpty ι] {S : A.M.Sub ι} (h : A.Word S) : cls S h = 0 :=
  (add_zero _).symm.trans (cls_add_of_isEmpty h 0)

theorem act_rel (g : GG Name) ⦃x y : Obj A⦄ (h : x ≈ y) :
    (⟨_, (A.act.hom g).app _ x.S, word_act g x.word⟩ : Obj A) ≈ ⟨_, (A.act.hom g).app _ y.S, word_act g y.word⟩ := by
  obtain ⟨e, h⟩ := h
  exact ⟨e, ((A.act.hom g).app_map _ _).symm.trans (congrArg _ h)⟩

instance : SMul (GG Name) (Iso A) :=
  ⟨fun g => Quotient.map (fun x => ⟨_, (A.act.hom g).app _ x.S, word_act g x.word⟩) (act_rel g)⟩

theorem smul_cls (g : GG Name) {S : A.M.Sub ι} (h : A.Word S) :
    g • cls S h = cls ((A.act.hom g).app ι S) (word_act g h) := rfl

instance : MulAction (GG Name) (Iso A) where
  one_smul a := by
    induction a using Iso.ind
    exact cls_congr (A.act.one _ _) _ _
  mul_smul g h a := by
    induction a using Iso.ind
    exact cls_congr (A.act.mul g h _ _) _ _

theorem Iso.smul_add (g : GG Name) (a b : Iso A) : g • (a + b) = g • a + g • b := by
  induction a using Iso.ind
  induction b using Iso.ind
  exact cls_congr (app_directSum _ _ _) _ _

end AbcFoundations.InvariantDegree
