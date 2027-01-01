import Comparison.Quasi
import Mathlib.Data.Fintype.Sum

/-! First-order definability with a finite tuple of parameters in the given world.
The only closure principles used to return a set to the world are ZF's own. -/
namespace UniversalDet.Boundary
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA
variable {D I J U V X Y A B R F G s t i j x y z : Z}


variable {α β : Type}

def Rel (D : Z) {α : Type} (P : (α → Z) → Prop) :=
  ∃ (γ : Type) (_ : Fintype γ) (c : γ → Z), InModel D c ∧
    ∃ p : Form (α ⊕ γ), ∀ v, InModel D v → (Holds D p (Sum.elim v c) ↔ P v)

namespace Rel
variable {P Q : (α → Z) → Prop}

theorem iff_of (h : Rel D P) (e : ∀ v, InModel D v → (P v ↔ Q v)) : Rel D Q := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  exact ⟨γ,g,c,hc,p,fun v hv => (t v hv).trans (e v hv)⟩

theorem varEq (a b : α) : Rel D (fun v => v a = v b) :=
  ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,.eq (.inl a) (.inl b),fun _ _ => Iff.rfl⟩

theorem varMem (a b : α) : Rel D (fun v => v a ∈ v b) :=
  ⟨Empty,inferInstance,Empty.elim,fun i => i.elim,.mem (.inl a) (.inl b),fun _ _ => Iff.rfl⟩

theorem param (a : α) (h : x ∈ D) : Rel D (fun v => v a = x) :=
  ⟨Unit,inferInstance,fun _ => x,fun _ => h,.eq (.inl a) (.inr ()),fun _ _ => Iff.rfl⟩

theorem lift (h : Rel D P) (f : α → β) : Rel D (fun v => P (v ∘ f)) := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  refine ⟨γ,g,c,hc,rename (Sum.map f id) p,fun v hv => ?_⟩
  rw [Holds,sat_rename]
  have e : Sum.elim v c ∘ Sum.map f (id : γ → γ) = Sum.elim (v ∘ f) c := by
    funext i; cases i <;> rfl
  rw [e]
  exact t _ (fun i => hv (f i))

theorem conj (h : Rel D P) (k : Rel D Q) : Rel D (fun v => P v ∧ Q v) := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  obtain ⟨δ,d,b,hb,q,u⟩ := k
  let f : α ⊕ γ → α ⊕ (γ ⊕ δ) := Sum.map id Sum.inl
  let l : α ⊕ δ → α ⊕ (γ ⊕ δ) := Sum.map id Sum.inr
  refine ⟨γ ⊕ δ,inferInstance,Sum.elim c b,Sum.rec hc hb,.conj (rename f p) (rename l q),?_⟩
  intro v hv
  have e : Sum.elim v (Sum.elim c b) ∘ f = Sum.elim v c := by funext i; cases i <;> rfl
  have a : Sum.elim v (Sum.elim c b) ∘ l = Sum.elim v b := by funext i; cases i <;> rfl
  rw [Holds,Form.sat,sat_rename,sat_rename,e,a]
  exact and_congr (t _ hv) (u _ hv)

theorem neg (h : Rel D P) : Rel D (fun v => ¬ P v) := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  exact ⟨γ,g,c,hc,.neg p,fun v hv => not_congr (t v hv)⟩

theorem imp (h : Rel D P) (k : Rel D Q) : Rel D (fun v => P v → Q v) :=
  (h.conj k.neg).neg.iff_of (by simp)

theorem disj (h : Rel D P) (k : Rel D Q) : Rel D (fun v => P v ∨ Q v) :=
  (h.neg.imp k).iff_of (by simp [or_iff_not_imp_left])

theorem iff (h : Rel D P) (k : Rel D Q) : Rel D (fun v => P v ↔ Q v) :=
  ((h.imp k).conj (k.imp h)).iff_of (by simp [iff_iff_implies_and_implies])

theorem ex {P : (α → Z) → Z → Prop}
    (h : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => ∃ x ∈ D, P v x) := by
  obtain ⟨γ,g,c,hc,p,t⟩ := h
  let f : Option α ⊕ γ → Option (α ⊕ γ) :=
    Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
  refine ⟨γ,g,c,hc,.ex (rename f p),fun v hv => ?_⟩
  rw [Holds,Form.sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have e : bindVar x (Sum.elim v c) ∘ f = Sum.elim (bindVar x v) c := by
    funext i; rcases i with (_|a)|b <;> rfl
  rw [sat_rename,e]
  exact t _ (hv.cons hx)

theorem all {P : (α → Z) → Z → Prop}
    (h : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => ∀ x ∈ D, P v x) :=
  (ex (P := fun v x => ¬ P v x) h.neg).neg.iff_of (by simp)

theorem sep (m : ModelsZF D) (hx : X ∈ D) {p : Z → Prop}
    (h : Rel D (fun v : Unit → Z => p (v ()))) : X.sep p ∈ D := by
  obtain ⟨γ,g,c,hc,q,k⟩ := h
  let e := Fintype.equivFin γ
  let f : Unit ⊕ γ → Option (Fin (Fintype.card γ)) := Sum.elim (fun _ => none) (some ∘ e)
  apply m.chooseSubset hx sep_subset (c ∘ e.symm) (fun i => hc (e.symm i)) (rename f q)
  intro x a
  rw [Holds,sat_rename,mem_sep,and_iff_right a]
  have t : bindVar x (c ∘ e.symm) ∘ f = Sum.elim (fun _ => x) c := by
    funext i
    cases i with
    | inl => rfl
    | inr b => exact congrArg c (e.symm_apply_apply b)
  rw [t]
  exact k _ (fun _ => m.trans _ hx a)

end Rel

structure Tm (D : Z) {α : Type} (f : (α → Z) → Z) : Prop where
  closed : ∀ v, InModel D v → f v ∈ D
  graph : Rel D (fun v : Option α → Z => v none = f (v ∘ some))

variable {f g : (α → Z) → Z} {P : (α → Z) → Z → Prop}

theorem Tm.var (i : α) : Tm D (fun v => v i) :=
  ⟨fun _ hv => hv i,Rel.varEq none (some i)⟩

theorem Tm.const (h : x ∈ D) : Tm D (fun _ : α → Z => x) :=
  ⟨fun _ _ => h,Rel.param none h⟩

theorem Tm.lift (h : Tm D f) (k : α → β) : Tm D (fun v => f (v ∘ k)) :=
  ⟨fun _ hv => h.closed _ (fun i => hv (k i)),h.graph.lift (Option.map k)⟩

theorem Tm.subst (h : Tm D f)
    (p : Rel D (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Rel D (fun v => P v (f v)) := by
  apply (Rel.ex (P := fun v x => x = f v ∧ P v x) (h.graph.conj p)).iff_of
  intro v hv
  exact ⟨by rintro ⟨_,_,rfl,t⟩; exact t, fun t => ⟨_,h.closed _ hv,rfl,t⟩⟩

theorem Tm.mem (h : Tm D f) (k : Tm D g) : Rel D (fun v => f v ∈ g v) :=
  h.subst (P := fun v x => x ∈ g v)
    ((k.lift some).subst (P := fun v y => v none ∈ y) (Rel.varMem (some none) none))

theorem Tm.eq (h : Tm D f) (k : Tm D g) : Rel D (fun v => f v = g v) :=
  h.subst (P := fun v x => x = g v) k.graph


end
end UniversalDet.Boundary

