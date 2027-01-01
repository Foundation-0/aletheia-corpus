import Goldberg.FixedReals

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

variable {φ : Form (Fin 2)} {T' : Z}

def NamesOne (M : Z) (ψ : Form (Option α)) (v : α → Z) (x : Z) :=
  InModel M v ∧ x ∈ M ∧ ∀ y ∈ M, Holds M ψ (bindVar y v) ↔ y = x

theorem NamesOne.identical {ψ : Form (Option α)} (a : NamesOne M ψ d' x) (b : NamesOne M ψ d' y) :
    x = y := (b.2.2 x a.2.1).mp ((a.2.2 x a.2.1).mpr rfl)

def alone (ψ : Form (Option α)) :=
  Form.neg (.ex (.conj (rename (Option.map some) ψ) (.neg (.eq none (some none)))))

theorem alone_iff (ψ : Form (Option α)) :
    Holds M (alone ψ) (bindVar x d') ↔ ∀ y ∈ M, Holds M ψ (bindVar y d') → y = x := by
  have e (y) : Holds M (rename (Option.map some) ψ) (bindVar y (bindVar x d')) ↔
      Holds M ψ (bindVar y d') := by
    have k : bindVar y (bindVar x d') ∘ (Option.map some) = bindVar y d' := by
      funext i; cases i <;> rfl
    unfold Holds
    rw [sat_rename,k]
  constructor
  · exact fun t y a h => by_contra (fun b => t ⟨_,a,(e _).mpr h,b⟩)
  exact fun t ⟨y,a,h,b⟩ => b (t y a ((e _).mp h))

theorem Passage.preserves_name [Fintype α] (ps : Passage M N f)
    {ψ : Form (Option α)} (h : NamesOne M ψ d' x) :
    NamesOne N ψ (f ∘ d') (f x) := by
  have t := Limit.in_bind h.2.1 h.1
  have r := (ps.truth (alone ψ) t).mp (alone_iff _ |>.mpr (fun _ i => (h.2.2 _ i).mp))
  have g := (ps.truth ψ t).mp ((h.2.2 _ h.2.1).mpr rfl)
  rw [←bind_apply] at r g
  exact ⟨fun i => ps.elem.maps (h.1 i),ps.elem.maps h.2.1,fun _ b =>
    ⟨(alone_iff _).mp r _ b,fun e => e.symm ▸ g⟩⟩

end
end VerificationMaster.Goldberg
