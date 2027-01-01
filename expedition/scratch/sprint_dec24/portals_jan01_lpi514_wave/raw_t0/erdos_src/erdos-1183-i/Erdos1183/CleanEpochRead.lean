import Erdos1183.CleanEpochLocal

/-!
All tests at slot (t,h) are computable from strictly earlier slots.
This file records the read sets of the chronological input, origin
guards and the evolving level before each later correction.
-/
namespace Erdos1183.Near.Schedule.Epoch
open Finset
open scoped Classical
noncomputable section

variable {J t u i s h k d n : ℕ} {R : ℝ} {κ : ℕ → ℕ → Type*}
  {p q : Epoch s κ}

structure Agrees (p q : Epoch s κ) (t h : ℕ) : Prop where
  word : p.word = q.word
  Z : p.Z = q.Z
  key : p.key = q.key
  earlier : ∀ u < t, p.table u = q.table u
  lower : ∀ k < h, p.table t k = q.table t k

namespace Agrees
variable (a : Agrees p q t h)
include a

theorem old_masks (hu : u < t) : p.masks u = q.masks u := by
  unfold masks
  rw [a.Z,a.key,a.earlier u hu]

theorem below (hk : k < h) : (p.masks t).through k = (q.masks t).through k := by
  apply Masks.gate_read
  · change p.Z ∩ draw (p.key t 0) (p.table t 0) =
      q.Z ∩ draw (q.key t 0) (q.table t 0)
    rw [a.Z,a.key,a.lower 0 (by omega)]
  · intro j _ hj
    change draw (p.key t j) (p.table t j) = draw (q.key t j) (q.table t j)
    rw [a.key,a.lower j (by omega)]

theorem old_apply (hu : u+n ≤ t) (w : Word s) :
    p.applyEdits u w n = q.applyEdits u w n := by
  induction n generalizing u w with
  | zero => rfl
  | succ n ih =>
    have he : p.edit u = q.edit u := by unfold edit; rw [a.old_masks (by omega : u < t)]
    rw [applyEdits,applyEdits,he]
    exact ih (by omega) _

theorem past (hi : i ≤ t) : p.output J (i-J) = q.output J (i-J) := by
  unfold output
  rw [a.word]
  by_cases hj : J ≤ i
  · exact a.old_apply (by omega) _
  rw [Nat.sub_eq_zero_of_le (by omega : i ≤ J)]
  rfl

theorem old_span (hu : u+n ≤ t) : p.span i R u n = q.span i R u n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have he : p.step i R u = q.step i R u := by
      unfold step
      rw [a.old_masks (by omega : u < t)]
    rw [span,span,he,ih (by omega)]

theorem state (hi : i < t) (hd : i+1+d ≤ t) :
    p.incoming J i R d = q.incoming J i R d := by
  have he : (p.origin J i R).initial = (q.origin J i R).initial := by
    change State.clear (flip (p.output J (i-J)) ((p.masks i).through (group i))) (group i) =
      State.clear (flip (q.output J (i-J)) ((q.masks i).through (group i))) (group i)
    rw [a.past hi.le,a.old_masks hi]
  rw [incoming,incoming,he,a.old_span hd]

theorem origin_mask (hk : k ≤ h) :
    (p.origin J t R).mask k = (q.origin J t R).mask k := by
  cases k with
  | zero => exact a.Z
  | succ k => exact a.below (by omega)

theorem covered :
    (p.origin J t R).covered (h+1) = (q.origin J t R).covered (h+1) := by
  apply propext
  constructor
  · intro hc k hk
    rw [← a.origin_mask (by omega : k ≤ h)]
    exact hc k hk
  · intro hc k hk
    rw [a.origin_mask (by omega : k ≤ h)]
    exact hc k hk

end Agrees
end
end Erdos1183.Near.Schedule.Epoch
