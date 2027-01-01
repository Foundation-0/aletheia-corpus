import Erdos1183.CleanYDeck

/-!
A complete clock for the remote inventories. The previous
record closes just before the first remote epoch, whose start
remains within the ordinary horizon of every band in the group.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Growth Growth.Time
open scoped Classical
noncomputable section

variable {B C i j A J n : ℕ}

def root (i : ℕ) := 2^lg i

def previous (B A : ℕ) := epoch B (remoteStart A-1)
def begins (B A : ℕ) := nextEpoch (previous B A)

theorem root_low (hi : 0 < i) : root i ≤ i := lg_lo hi

theorem root_high (i : ℕ) : i < 2*root i := by
  rw [root,← pow_succ']
  exact lg_hi i

theorem root_eq (i : ℕ) : root (root i) = root i := by
  exact congrArg (fun n => (2:ℕ)^n) (show lg (2^lg i) = lg i from Nat.log_pow (by decide) _)

theorem previous_epoch (B A : ℕ) : epoch B (previous B A) = previous B A := epoch_idem ..
theorem begins_epoch (B A : ℕ) : epoch B (begins B A) = begins B A :=
  epoch_first B (indexAt B (remoteStart A-1)+1)

theorem previous_high (ha : B < 2*A) : previous B A < remoteStart A := by
  have hh : 3*A ≤ remoteStart A :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact (epoch_le (show B < remoteStart A-1 by omega)).trans_lt (by omega)

theorem begins_low (B A : ℕ) : remoteStart A ≤ begins B A := by
  have ht : remoteStart A - 1 < begins B A := epoch_end _ _
  omega

theorem begins_iff (ha : B < 2*A) :
    begins B A ≤ first B n ↔ remoteStart A ≤ first B n := by
  refine ⟨fun h => (begins_low ..).trans h,fun h => ?_⟩
  have hh : first B (indexAt B (remoteStart A-1)) < first B n :=
    (previous_high ha).trans_le h
  exact (first_strict B).monotone (Nat.succ_le_of_lt ((first_strict B).lt_iff_lt.mp hh))

structure Calendar (B C : ℕ) : Prop where
  large : 100 ≤ B
  reach : ∀ A, B < 2*A → 4*A*(rank (2*A)+1)^20 ≤ horizon A
  ready : ∀ A, B < 2*A → ∀ J, remoteStart A ≤ J → J ≤ 2^(C*A) →
    ∀ n ≤ 32*(lg J+1), Active A J n

theorem calendar (C : ℕ) : ∀ᶠ B in atTop, Calendar B C := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (start_fits.and (active C))
  filter_upwards [eventually_ge_atTop 100,eventually_ge_atTop (2*a)] with B hb ht
  exact ⟨hb,fun A h => (ha A (by omega)).1,fun A h => (ha A (by omega)).2⟩

namespace Calendar
variable (c : Calendar B C)
include c

theorem previous_low (_ha : B < 2*A) : 2*A < previous B A := by
  have hb : B < previous B A := epoch_gt ..
  have hm : 3*A ≤ remoteStart A := Nat.le_mul_of_pos_right _ (by positivity)
  have ht := (hm.trans (begins_low B A))
  have hh := next_small (c.large.trans hb.le)
  unfold begins at ht
  omega

theorem begins_high (ha : B < 2*A) : begins B A < 4*A*(rank (2*A)+1)^20 := by
  have hh := next_small (c.large.trans (show B < previous B A from epoch_gt ..).le)
  have hu := previous_high ha
  unfold remoteStart at hu
  unfold begins
  rw [mul_assoc] at hu ⊢
  omega

theorem before (ha : B < 2*A) : begins B A ≤ horizon A :=
  (c.begins_high ha).le.trans (c.reach _ ha)

theorem begins_safe (hi : B < i) : begins B (root i) ≤ horizon i :=
  (c.before (hi.trans (root_high i))).trans
    (horizon_increasing (root_low (Nat.zero_lt_of_lt hi)))

end Calendar
end
end Erdos1183.Near.Remote
