import Erdos1183.WorldAccount

/-! The universal price is small enough for all active prior reports,
including bands assigned strictly before their first edit. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {α : Type} [Fintype α] {R : α → Record} {μ ν : Law α} {c d : ℝ}
namespace Fees
open Remote Levy


def Cheap (B : ℕ) := horizon (assign B)+7 ≤ limit B

theorem cheap : ∀ᶠ B in atTop, Cheap B := by
  have ht : Tendsto assign atTop atTop :=
    tendsto_atTop_mono (fun x => front_mono (Nat.le_add_right x (x/10))) front_large
  filter_upwards [height_upper,rank_large.eventually (eventually_ge_atTop 100),
    ht.eventually future_small] with B h hr hf
  have he : assign B + 10 ≤ slab (horizon B) :=
    Nat.add_le_add_right (front_mono
      (show B+B/10 ≤ 2*horizon B by have := horizon_ge B; omega)) _
  have ha : lg (assign B) ≤ rank B / 8 :=
    lg_le ((show assign B < 2^(rank B / 8) by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)))
  have hb : 16*horizon (assign B) ≤ depth B := by
    rw [show (16:ℕ) = 2^4 by decide]
    refine (Nat.mul_le_mul_left _ (lg_hi _).le).trans ?_
    rw [← pow_add,depth]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hc : 16 ≤ depth B := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 4 ≤ 19*rank B/20 by omega)
  unfold Cheap limit
  omega

theorem Cheap.light (h : Cheap B) (hn : n ≤ horizon (assign B)+1) :
    balance B D U V * (4*2^n) ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (total_le ..) (by positivity : (0:ℝ) ≤ 4*2^n)).trans ?_
  have hh : (2:ℝ)^(n+4) ≤ 2^limit B :=
    pow_le_pow_right₀ (by norm_num) (by unfold Cheap at h; omega)
  rw [fund,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  rw [pow_add] at hh
  linarith only [hh,pow_nonneg (by norm_num : (0:ℝ) ≤ 2) n]

theorem Cheap.band (h : Cheap B) (hi : i < assign B) (hn : n ≤ horizon i + 1) :
    balance B D U V * (4*2^n) ≤ 1 :=
  h.light (hn.trans (Nat.succ_le_succ (horizon_increasing hi.le)))

end Fees
end World
end
end Erdos1183
