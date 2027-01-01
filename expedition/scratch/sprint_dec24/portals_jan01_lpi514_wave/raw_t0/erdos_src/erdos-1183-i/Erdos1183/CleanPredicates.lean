import Erdos1183.CleanHeld

/-!
Write each of the four active gate predicates in terms of the actual
masks and visible errors only. This removes any requirement to compare
the unread portions of a whole table.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J i d s t h : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p : Epoch s κ} {z : Word s} {u : State s}

theorem shortage_iff (hh : h < group i) :
    p.Failed J i R z i h ↔
      (p.origin J i R).covered (h+1) ∧
      ((p.masks i).through h).card < quota J i s R (h+1) ∧
      (errors (p.origin J i R).word z \ (p.masks i).through h).card ≤ excess R i := by
  rw [Failed,compiled,ite_eq_left rfl,opening,ite_eq_right hh.ne]
  have he : (p.masks i).through h =
      (p.origin J i R).input (h+1) ∩ draw (p.key i h) (p.table i h) :=
    p.mask_gate J i h R
  rw [he]
  rfl

theorem final_iff :
    p.Failed J i R z i (group i) ↔
      (p.origin J i R).covered (group i+1) ∧
      (errors (flip (p.origin J i R).word (p.edit i)) z).card ≤ quotaErrors R i := by
  rw [Failed,compiled,ite_eq_left rfl,opening,ite_eq_left rfl]
  have he : p.edit i = (p.origin J i R).mask (group i) ∩
      draw (p.key i (group i)) (p.table i (group i)) := (p.origin J i R).extend
  rw [he]
  rfl

theorem refresh_iff :
    p.table t (group t) ∈ (p.continuation i R z t (group t) d u).bad ↔
      ((p.step i R t).refresh u ∧ u.Good z (allowance (quotaErrors R i) d)) ∧
      (errors (flip u.word (p.edit t)) z).card ≤ allowance (quotaErrors R i) (d+1) := by
  simp only [continuation,ite_true]
  have he : p.edit t = (p.masks t).through (group t-1) ∩
      draw (p.key t (group t)) (p.table t (group t)) := (p.masks t).extend_eq (group_pos _)
  rw [he]
  rfl

theorem erase_iff (hh : h < group t) :
    p.table t h ∈ (p.continuation i R z t h d u).bad ↔
      (u.level = h ∧ 0 < h) ∧ u.Good z (allowance (quotaErrors R i) d) ∧
      (t ≤ i+live i → ((p.masks t).through h).card < trigger R i) ∧
      (u.openErrors z \ (p.masks t).through h).card ≤ allowance (quotaErrors R i) (d+1) := by
  simp only [continuation,ite_eq_right hh.ne]
  by_cases he : h = u.level ∧ 0 < h
  · rw [ite_eq_left he]
    obtain ⟨rfl,hp⟩ := he
    have hm : (p.masks t).through _ =
        (p.masks t).through (u.level-1) ∩ draw (p.key t u.level) (p.table t u.level) :=
      (p.masks t).extend_eq hp
    rw [hm]
    simp only [Step.eraseTest,Test.active,Test.bad,Test.erase,Set.mem_ofPred_eq,step,
      decide_eq_true_eq,hh,hp,true_and,and_self]
  rw [ite_eq_right he]
  have hn : ¬(u.level = h ∧ 0 < h) := fun h' => he ⟨h'.1.symm,h'.2⟩
  simp [hn,idle,Test.bad]

end
end Erdos1183.Near.Schedule.Epoch
