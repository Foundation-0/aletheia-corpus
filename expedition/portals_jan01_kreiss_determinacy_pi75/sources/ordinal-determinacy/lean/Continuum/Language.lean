import Continuum.Checked
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}

/-- Parameters are finite and must belong to the actual structure.
Free variables and parameter slots are disjoint. -/
def Pred (M : Z) (T : Z → Prop) (Q : Env α → Prop) :=
  ∃ (β : Type) (_ : Fintype β) (v : Env β) (φ : Form (α ⊕ β)), InModel M v ∧
    (∀ i, T (v i)) ∧ ∀ w, InModel M w → (Holds M φ (Sum.elim w v) ↔ Q w)

def Def (M : Z) (T : Z → Prop) (x : Z) :=
  x ∈ M ∧ Pred M T (fun w : Env Unit => w () = x)

def Class (M : Z) (T : Z → Prop) (A : Z) :=
  Pred M T (fun w : Env Unit => w () ∈ A)

namespace Pred
theorem of_code {S : Z → Env α → Prop} (m : ModelsZF M) (e : Expressible S) :
    Pred M T (S M) := by
  obtain ⟨φ,h⟩ := e
  refine ⟨Empty,inferInstance,Empty.elim,rename Sum.inl φ,fun i => i.elim,fun i => i.elim,?_⟩
  intro v hv
  unfold Holds
  rw [sat_rename]
  exact h _ m.trans _ _ hv

theorem pure (φ : Form α) : Pred M T (Holds M φ) := by
  refine ⟨Empty,inferInstance,Empty.elim,rename Sum.inl φ,fun i => i.elim,fun i => i.elim,?_⟩
  intro v _
  unfold Holds
  rw [sat_rename]
  rfl

theorem change {S : Env α → Prop} (h : Pred M T Q)
    (e : ∀ v, InModel M v → (Q v ↔ S v)) : Pred M T S := by
  obtain ⟨γ,c,v,φ,a,b,k⟩ := h
  exact ⟨γ,c,v,φ,a,b,fun w i => (k w i).trans (e w i)⟩

theorem relabel (h : Pred M T Q) (f : α → β) : Pred M T (fun v => Q (v ∘ f)) := by
  obtain ⟨γ,c,v,φ,a,b,k⟩ := h
  refine ⟨γ,c,v,rename (Sum.map f id) φ,a,b,?_⟩
  intro w i
  have eq : Sum.elim w v ∘ Sum.map f id = Sum.elim (w ∘ f) v := by
    funext j; cases j <;> rfl
  unfold Holds
  rw [sat_rename,eq]
  exact k _ (fun _ => i _)

theorem conj {S : Env α → Prop} (h : Pred M T Q) (g : Pred M T S) :
    Pred M T (fun v => Q v ∧ S v) := by
  obtain ⟨β,c,v,φ,a,b,k⟩ := h
  obtain ⟨γ,d,w,ψ,e,f,l⟩ := g
  let i : α ⊕ β → α ⊕ (β ⊕ γ) := Sum.map id Sum.inl
  let j : α ⊕ γ → α ⊕ (β ⊕ γ) := Sum.map id Sum.inr
  refine ⟨β ⊕ γ,inferInstance,Sum.elim v w,.conj (rename i φ) (rename j ψ),?_,?_,?_⟩
  · rintro (p|p); exact a p; exact e p
  · rintro (p|p); exact b p; exact f p
  intro u hu
  have x : Sum.elim u (Sum.elim v w) ∘ i = Sum.elim u v := by funext z; cases z <;> rfl
  have y : Sum.elim u (Sum.elim v w) ∘ j = Sum.elim u w := by funext z; cases z <;> rfl
  unfold Holds
  rw [Form.sat,sat_rename,sat_rename,x,y]
  exact and_congr (k _ hu) (l _ hu)

theorem neg (h : Pred M T Q) : Pred M T (fun v => ¬ Q v) := by
  obtain ⟨γ,c,v,φ,a,b,k⟩ := h
  exact ⟨γ,c,v,.neg φ,a,b,fun w i => not_congr (k w i)⟩

theorem bind {S : Env (Option α) → Prop} (h : Pred M T S) :
    Pred M T (fun v => ∃ x ∈ M, S (bindVar x v)) := by
  obtain ⟨γ,c,v,φ,a,b,k⟩ := h
  let i : Option α ⊕ γ → Option (α ⊕ γ) := Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr)
  refine ⟨γ,c,v,.ex (rename i φ),a,b,?_⟩
  intro w hw
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  have e : bindVar x (Sum.elim w v) ∘ i = Sum.elim (bindVar x w) v := by
    funext j; rcases j with ((_|_)|_) <;> rfl
  rw [sat_rename,e]
  exact k _ (hw.cons hx)

theorem fix {S : Env (Option α) → Prop} (h : Pred M T S) (d : Def M T x) :
    Pred M T (fun v => S (bindVar x v)) := by
  apply ((Pred.conj (d.2.relabel (fun _ => (none : Option α))) h).bind).change
  intro v _
  constructor
  · rintro ⟨y,_,(e : y = x),a⟩
    exact e ▸ a
  exact fun a => ⟨_,d.1,rfl,a⟩

end Pred
end
end CanonicalContinuum.Definition
