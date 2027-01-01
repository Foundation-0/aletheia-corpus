import Erdos1183.CleanLevySlack
import Erdos1183.GrowthReach

/-!
An assigned witness can be much longer than exp(J). The relevant
quantities are its logarithmic length for local lemma comparison
and its allowed fractional erosion for a direct thinning estimate.
-/
namespace Erdos1183.Near.Remote
open Finset Filter Erdos1183.Growth Erdos1183.Growth.Time Erdos1183.Growth.Design
open Schedule
open scoped Classical
noncomputable section

variable {i J n : ℕ}

theorem weight : ∀ᶠ i in atTop, ∀ J ≤ horizon i, 4*Levy.depth J ≤ stretch i := by
  filter_upwards [rank_stable 30 100,rank_strong 512 1] with i h hi
  rw [pow_one] at hi
  intro J hJ
  have hf : 100*rank J ≤ 101*rank i := by
    rcases le_total J i with hj|hj
    · have := rank_mono hj
      omega
    exact h J hj hJ
  rw [Levy.depth,stretch,show (4:ℕ) = 2^2 by decide,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog; omega)

theorem assigned_size : ∀ᶠ J in atTop,
    assign J + 12 ≤ Levy.depth J ∧ (assign J:ℝ) ≤ Real.exp J := by
  filter_upwards [height_upper,rank_large.eventually (eventually_ge_atTop 100),
    rank_weak 1 1] with J h hr hw
  have he : assign J + 10 ≤ slab (horizon J) :=
    Nat.add_le_add_right (front_mono
      (show J + J/10 ≤ 2*horizon J by have := horizon_ge J; omega)) _
  have hd : 4*2^(rank J/8) ≤ Levy.depth J := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega : 2+rank J/8 ≤ 19*rank J/20)
  have := Nat.pow_pos (n := rank J/8) (by decide : 0 < (2:ℕ))
  refine ⟨by omega,?_⟩
  rw [pow_one,one_mul] at hw
  refine le_trans ?_ (Levy.two J)
  exact_mod_cast (show assign J ≤ 2^J by
    exact (Nat.le_add_right _ 10).trans ((he.trans h).trans
      (Nat.pow_le_pow_right (by decide) (by omega : rank J/8 ≤ J))))

theorem ample (c : ℕ) : ∀ᶠ J in atTop, ∀ n ≤ 32*(lg J+1),
    c*(n+1)*(n+2) ≤ J := by
  filter_upwards [lg_large.eventually (pow_small (c*34*34) 2),eventually_gt_atTop 0] with J h hJ
  intro n hn
  refine le_trans ?_ (h.trans (lg_lo hJ))
  let k := lg J+1
  have hh : n+2 ≤ 34*k := by unfold k; omega
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans hh)) hh).trans_eq ?_
  unfold k
  ring

theorem smaller : ∀ᶠ i in atTop, stretch i ≤ 2^i := by
  filter_upwards [rank_weak 1 1] with i h
  rw [pow_one,one_mul] at h
  exact Nat.pow_le_pow_right (by decide) (by unfold scaleLog; omega)

end
end Erdos1183.Near.Remote
