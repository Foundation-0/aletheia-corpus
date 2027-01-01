import Erdos1183.CleanCredits
import Erdos1183.CleanEpochRow

/-!
The compiled current-column test has a pointwise probability bound
on each history for which the corresponding key has multiplicity at
most two. Inactive terms are free.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J i t h d s : ℕ} {R : ℝ} {A : ℕ → ℝ}
  {κ : ℕ → ℕ → Type*} {p : Epoch s κ} {z : Word s}

theorem positive_rate (ht : 16 ≤ t) (hh : 0 < h) :
    drawRate J A (t,h) = ⟨rate t (group t) h,rate_valid ht _ _⟩ := by
  have he : gate J t (A t) h ∈ Set.Icc (0:ℝ) 1 := by
    rw [gate_positive _ _ _ _ hh]
    exact rate_valid ht _ _
  unfold drawRate
  rw [dite_eq_left he]
  exact Subtype.ext (gate_positive J t h (A t) hh)

namespace Epoch
variable [∀ t h, Fintype (κ t h)]

theorem start_price (v : Scale J i s (A i)) (hh : h ≤ group i)
    (hd : Double (p.key i h)) :
    (p.compiled J i (A i) z i h).demand (drawRate J A (i,h)).2 ≤
      Real.exp (-coarseLoss (A i) i) := by
  have he : drawRate J A (i,h) = ⟨gate J i (A i) h,v.gate_valid h⟩ :=
    Subtype.ext (drawRate_eq v.large v.epoch v.pos.le v.slow)
  rw [he,compiled,ite_eq_left rfl,opening]
  have hr : Real.exp (-(A i)*i^2/32) ≤ Real.exp (-coarseLoss (A i) i) := by
    rw [Real.exp_le_exp,coarseLoss,originCredit]
    linarith only [v.area]
  rcases hh.eq_or_lt with rfl|hl
  · rw [ite_eq_left rfl]
    exact (finish_price v hd).trans hr
  rw [ite_eq_right hl.ne]
  exact (short_price v hl hd).trans hr

theorem later_price (v : Scale J i s (A i)) (hd : d ≤ i^2)
    (hk : Double (p.key (i+(d+1)) h))
    (hb : p.table (i+(d+1)) h ∈ (p.compiled J i (A i) z (i+(d+1)) h).bad) :
    (p.compiled J i (A i) z (i+(d+1)) h).demand (drawRate J A (i+(d+1),h)).2 ≤
      Real.exp (-fineLoss (A i) i) := by
  have hi : i < i+(d+1) := by omega
  have ht := v.large.sixteen.trans hi.le
  let u := p.incoming J i (A i) d
  have hw : u.level ≤ group i+1 := p.incoming_bound _ _ _ _
  have hl : group i ≤ u.level := (p.incoming_levels v.large.1 J d (A i)).1
  have hc : p.compiled J i (A i) z (i+(d+1)) h =
      p.continuation i (A i) z (i+(d+1)) h d u := by
    rw [compiled,ite_eq_right hi.ne,ite_eq_left hi,show i+(d+1)-(i+1) = d by omega]
  rw [hc] at hb ⊢
  by_cases he : h = group (i+(d+1))
  · subst h
    have hp := group_pos (i+(d+1))
    rw [positive_rate ht hp]
    simp only [continuation,ite_true] at hb ⊢
    have hr : (p.later i (A i) d).refresh u := hb.1.1
    rcases hr with hh|hh
    · exact (same_price (q := u) v hw hh hk).trans (v.fine_now hd)
    have hj : i+(d+1) ≤ i+live i := of_decide_eq_true hh.2.1
    refine (promoted_price (q := u) v hl hh.1 hj hk).trans ?_
    exact (v.extra_now (hj.trans v.large.live_le)).trans
      (Real.exp_le_exp.mpr (neg_le_neg v.fine_extra))
  simp only [continuation,ite_eq_right he] at hb ⊢
  by_cases hu : h = u.level ∧ 0 < h
  · obtain ⟨rfl,hp⟩ := hu
    rw [ite_eq_left ⟨rfl,hp⟩,positive_rate ht hp]
    exact (old_price (q := u) v hw hk).trans (v.fine_now hd)
  rw [ite_eq_right hu] at hb
  exact False.elim hb

end Epoch
end
end Erdos1183.Near.Schedule
