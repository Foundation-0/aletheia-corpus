import Erdos1183.CleanWitnessCost
import Erdos1183.TimeEpoch

/-!
Remote epochs may use one common hit rate for all active dyadic
groups. The starting condition still leaves twelve powers of rank
after paying the number of groups and two factors of elapsed time.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Growth Growth.Time
open scoped Classical
noncomputable section

variable {J A i n : ℕ}

def remoteStart (A : ℕ) := 3*A*(rank (2*A)+1)^20
def remoteRate (J : ℕ) := (J:ℝ)/(512*((lg J:ℝ)+1))
def centre (A : ℕ) := Schedule.Levy.depth (horizon A)
def exponent (A J : ℕ) := remoteRate J*centre A
def charge (A J : ℕ) := Real.exp (-exponent A J)
def loadFactor (i : ℕ) := (rank i+1)^12

theorem far (C : ℕ) : ∀ᶠ k in atTop, C*(k+1)^3 ≤ 2^(k/3) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (pow_small (C*27) 3)
  filter_upwards [eventually_ge_atTop (3*n)] with k hk
  refine le_trans ?_ (hn (k/3) (by omega))
  have h := Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (show k+1 ≤ 3*(k/3+1) by omega) 3)
  exact h.trans_eq (by ring)

theorem strength (C : ℕ) : ∀ᶠ i in atTop, ∀ J, i*(rank i+1)^13 ≤ J →
    C*(lg J+1)^3 * i * loadFactor i ≤ J := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (lg_large.eventually (far C))
  filter_upwards [rank_strong (C*27) 3,rank_weak 1 12,eventually_ge_atTop k,
    eventually_gt_atTop 0] with i hs hw hb hi
  intro J hj
  have hu : i ≤ J := (Nat.le_mul_of_pos_right _ (by positivity)).trans hj
  by_cases he : lg J+1 ≤ 3*(lg i+1)
  · have hh : C*(lg J+1)^3 ≤ rank i+1 :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _)).trans
        (le_trans (le_of_eq (by ring)) (hs.trans (Nat.le_succ _)))
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right i hh)).trans
      (le_trans (le_of_eq (by unfold loadFactor; ring)) hj)
  have hh := hk J (hb.trans hu)
  rw [one_mul] at hw
  refine (Nat.mul_le_mul (Nat.mul_le_mul hh (lg_hi i).le)
    (hw.trans (lg_hi i).le)).trans ?_
  rw [← pow_add,← pow_add]
  exact (Nat.pow_le_pow_right (by decide) (by omega :
    lg J/3+(lg i+1)+(lg i+1) ≤ lg J)).trans (lg_lo (hi.trans_le hu))

theorem starts (hi : i ≤ 2*A) : i*(rank i+1)^13 ≤ remoteStart A :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.succ_le_succ (rank_mono hi)) 13).trans
    (Nat.pow_le_pow_right (by positivity) (by decide)))

theorem powerful (C : ℕ) : ∀ᶠ A in atTop, ∀ i, A ≤ i → i ≤ 2*A → ∀ J, remoteStart A ≤ J →
    C*(lg J+1)^3*i*loadFactor i ≤ J := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (strength C)
  filter_upwards [eventually_ge_atTop k] with A ha
  exact fun i hi ht J hj => hk i (ha.trans hi) _ ((starts ht).trans hj)

end
end Erdos1183.Near.Remote
