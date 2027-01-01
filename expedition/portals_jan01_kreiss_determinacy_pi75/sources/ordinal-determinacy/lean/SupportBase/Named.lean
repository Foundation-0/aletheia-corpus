import SupportBase.Consequences
import Foundations.Levy

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {a b c d : Z} {R : Z → Prop} {α : Type}

def Named (W : Z) (R : Z → Prop) (x : Z) := x ∈ W ∧
  ∃ n : ℕ, ∃ p : Form (Option (Fin n)), ∃ v : Fin n → Z,
    InModel W v ∧ (∀ i, R (v i)) ∧ ∀ y ∈ W, Holds W p (bindVar y v) ↔ y = x

def Predicate (W : Z) (R : Z → Prop) (P : (α → Z) → Prop) :=
  ∃ (β : Type) (_ : Fintype β) (f : β → Z) (p : Form (α ⊕ β)),
    InModel W f ∧ (∀ i, R (f i)) ∧
      ∀ v, InModel W v → (Holds W p (Sum.elim v f) ↔ P v)

theorem first_order (m : ModelsZF W) {P : Z → (α → Z) → Prop} (e : Expressible P) :
    Predicate W R (P W) := by
  obtain ⟨p,h⟩ := e
  refine ⟨Empty,inferInstance,Empty.elim,rename Sum.inl p,fun i => i.elim,fun i => i.elim,?_⟩
  intro v hv
  unfold Holds
  rw [sat_rename]
  exact h _ m.trans _ _ hv

theorem fix {P : (Option α → Z) → Prop} (h : Predicate W R P) (od : Named W R a) :
    Predicate W R (fun v => P (bindVar a v)) := by
  obtain ⟨β,fβ,f,p,hf,fo,corr⟩ := h
  obtain ⟨ha,n,q,g,hg,go,uniq⟩ := od
  let t := Sum.elim f g
  let l : Option α ⊕ β → Option (α ⊕ (β ⊕ Fin n)) :=
    Sum.elim (Option.map Sum.inl) (some ∘ Sum.inr ∘ Sum.inl)
  let r : Option (Fin n) → Option (α ⊕ (β ⊕ Fin n)) := Option.map (Sum.inr ∘ Sum.inr)
  refine ⟨β ⊕ Fin n,inferInstance,t,.ex (.conj (rename r q) (rename l p)),?_,?_,?_⟩
  · rintro (i|i)
    · exact hf i
    · exact hg i
  · rintro (i|i)
    · exact fo i
    · exact go i
  intro v hv
  have hl (u) : bindVar u (Sum.elim v t) ∘ l = Sum.elim (bindVar u v) f := by
    funext i; rcases i with ((_|i)|i) <;> rfl
  have hr (u) : bindVar u (Sum.elim v t) ∘ r = bindVar u g := by
    funext i; cases i <;> rfl
  have left (u) : Holds W (rename l p) (bindVar u (Sum.elim v t)) ↔
      Holds W p (Sum.elim (bindVar u v) f) := by unfold Holds; rw [sat_rename,hl]
  have right (u) (hu : u ∈ W) : Holds W (rename r q) (bindVar u (Sum.elim v t)) ↔ u = a := by
    unfold Holds
    rw [sat_rename,hr]
    exact uniq u hu
  constructor
  · rintro ⟨u,hu,s,k⟩
    obtain rfl := (right u hu).mp s
    exact (corr _ (hv.cons hu)).mp ((left _).mp k)
  exact fun k => ⟨a,ha,(right a ha).mpr rfl,(left _).mpr ((corr _ (hv.cons ha)).mpr k)⟩

theorem unique {P : (Unit → Z) → Prop} (h : Predicate W R P)
    (hx : x ∈ W) (ok : ∀ y ∈ W, P (fun _ => y) ↔ y = x) : Named W R x := by
  obtain ⟨β,fβ,f,p,hf,fo,corr⟩ := h
  let e := Fintype.equivFin β
  let t : Unit ⊕ β → Option (Fin (Fintype.card β)) := Sum.elim (fun _ => none) (some ∘ e)
  refine ⟨hx,_,rename t p,f ∘ e.symm,fun i => hf _,fun i => fo _,?_⟩
  intro y hy
  have hv : bindVar y (f ∘ e.symm) ∘ t = Sum.elim (fun _ => y) f := by
    funext i; cases i with
    | inl i => rfl
    | inr i => exact congrArg f (e.symm_apply_apply i)
  unfold Holds
  rw [sat_rename,hv]
  exact (corr _ (fun _ => hy)).trans (ok _ hy)

theorem atom (hx : x ∈ W) (ho : R x) : Named W R x :=
  ⟨hx,1,.eq none (some 0),fun _ => x,fun _ => hx,fun _ => ho,fun _ _ => Iff.rfl⟩

theorem apply_four {F : Operation} (m : ModelsZF W) (code : OrdinalDefinition.Code F)
    (ha : Named W R a) (hb : Named W R b) (hc : Named W R c) (hd : Named W R d)
    (hx : x ∈ W) (ok : ∀ y ∈ W, F W a b c d y ↔ y = x) : Named W R x := by
  have p := first_order (R := R) m (code (ι := Option (Option (Option (Option Unit)))) none (some none)
    (some (some none)) (some (some (some none))) (some (some (some (some ())))))
  exact unique (fix (fix (fix (fix p ha) hb) hc) hd) hx ok

end Names
end
end VerificationMaster.Support
