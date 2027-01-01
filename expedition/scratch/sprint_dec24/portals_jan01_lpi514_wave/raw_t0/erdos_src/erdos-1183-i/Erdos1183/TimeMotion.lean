import Erdos1183.TimePrepared

/-! The moving, regular and smooth hypotheses from a single
band preparation. An allowed footprint includes the padding. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
namespace Kit
variable {H : ℕ} {v : Kit H}
open Time
namespace Prepared
variable (h : v.Prepared i) {top : ℕ}
include h

theorem motion (ht : border i ≤ top) : v.book.Moving top i (pad i) := by
  have hi := h.footprint
  have hp : 0 < pad i := by unfold pad;positivity
  have h₁ := h.reach.later (h.back.trans (Nat.le_succ _))
  have h₂ := h.sufficient.trans (h.back.trans (Nat.le_succ _))
  exact ⟨by omega,((v.large _ h₂).short h₁).trans_le (v.tall h₂).1,
    fun hx => v.separate hx h₁,fun hx => v.valid hx hp (h.reach.later h.back)⟩

theorem regular (hj : Time.back i ≤ j) (hu : v.book.P j ≠ 1) :
    (v.book.slot j).Valid (pad i) :=
  v.valid hu (by unfold pad;positivity) (h.reach.later hj)

theorem smooth : v.book.Smooth (Time.back i) i (pad i) := by
  refine ⟨fun j hj => h.regular (mem_Icc.mp hj).1,?_⟩
  intro j hj
  have ht := h.sufficient.trans (mem_Icc.mp hj).1
  have hu := (v.large _ ht).four (h.reach.later (mem_Icc.mp hj).1)
  have h₁ := (v.tall ht).1
  omega

theorem lines {α : Type*} {s : Finset α} {X Y : α → ℤ}
    (ht : border i ≤ top) (hb : ∀ x ∈ s, v.book.Band i (Y x))
    (hc : ∀ x ∈ s, ∀ j ≤ pad i, v.book.Q (border i) (Layout.posAt (X x) (Y x) j) =
      v.book.Q (border i) (X x)) :
    v.book.Lines top (Time.back i) i (border i) (pad i) s X Y :=
  ⟨h.back,border_gt h.pos,ht,by unfold pad;positivity,hb,hc,
    fun _ hj _ => h.regular hj⟩
end Prepared
end Kit
end Design
end
end Erdos1183.Growth
