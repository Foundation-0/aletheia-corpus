import Goldberg.HCBasic

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

theorem ambient_rel (m : ModelsZF D) (x : X ∈ D) {p : (α → Z) → Prop}
    (h : Boundary.Rel X p) :
    ∃ q, Boundary.Rel D q ∧ ∀ v, InModel X v → (q v ↔ p v) := by
  obtain ⟨γ,t,c,d,ψ,g⟩ := h
  let l : α ⊕ γ → α ⊕ Option γ := Sum.map id some
  let b := bindVar X c
  let r := Limit.relativize (Sum.inr none) l ψ
  have y : InModel D b := Limit.in_bind x (fun i => m.trans _ x (d i))
  refine ⟨fun v => Holds D r (Sum.elim v b),⟨Option γ,inferInstance,b,y,r,fun _ _ => Iff.rfl⟩,?_⟩
  intro v i
  have k : Sum.elim v b ∘ l = Sum.elim v c := by funext u; cases u <;> rfl
  apply (Limit.sat_relativize (m.trans _ x) ψ (Sum.inr none) l (Sum.elim v b) rfl).trans
  rw [k]
  exact g _ i

theorem ht_sep [Fintype α] (m : ModelsZF D) (dc : DC D)
    (a : Tm (hereditary D) f)
    (p : Boundary.Rel (hereditary D) (fun v : Option α → Z => P (v ∘ some) (v none))) :
    Tm (hereditary D) (fun v => (f v).sep (P v)) := by
  have t := objects_trans m m.omega_mem
  apply ht_by_mem t
  · intro v h
    have b := a.closed _ h
    have y : hereditary D ∈ D := objects_old m m.omega_mem
    obtain ⟨q,g,k⟩ := ambient_rel m y p
    have g' : Boundary.Rel D (fun v : Option α → Z => q (bindVar (v none) (v ∘ some))) := by
      apply g.iff_of
      intro e _
      rw [show bindVar (e none) (e ∘ some) = e by funext i; cases i <;> rfl]
    have k' := g'.fixed (P := fun v x => q (bindVar x v)) (fun i => m.trans _ y (h i))
    have e : (f v).sep (P v) = (f v).sep (fun x => q (bindVar x v)) := by
      ext x
      rw [mem_sep,mem_sep]
      exact and_congr_right fun j => (k (bindVar x v) (Limit.in_bind (t _ b j) h)).symm
    rw [e]
    exact hc_subset m dc b (Rel.sep m (m.trans _ y b) k') sep_subset
  exact (((Tm.var none).mem (a.lift some)).conj p).iff_of (fun _ _ => mem_sep.symm)

end
end VerificationMaster.Goldberg
