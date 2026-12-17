import Conjectures.Asides.Xkcd2529Moments

/-! # Approximate one tail probability from a finite table of joint counts -/

namespace MarbleWalk.Approx
open Finset
noncomputable section

def estimate (N k h : ℕ) (B : ℝ) (d : ℕ) :=
  1 - row B (fun j => moments N k h j) d 0 /
    T (arg B 0) d / (space (N*k)).card

theorem estimate_eq (N k h : ℕ) (B : ℝ) (d : ℕ) :
    estimate N k h B d =
    (∑ w ∈ space (N*k), detector B d (R N k h w)) / (space (N*k)).card := by
  unfold estimate detector
  rw [row_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← Finset.sum_div,
    sub_div,div_self (count_pos _).ne']
  simp only [pow_zero,one_mul]

theorem tail_eq (N k h : ℕ) :
    1 - lowerTail N k h =
      (∑ w ∈ space (N*k), bit (h < maximum N k w)) / (space (N*k)).card := by
  have e (w : Path) : bit (h < maximum N k w) = 1-bit (maximum N k w ≤ h) := by
    rcases le_or_gt (maximum N k w) h with ht|ht
    · rw [bit_true ht,bit_false (not_lt.mpr ht),sub_self]
    rw [bit_true ht,bit_false (not_le.mpr ht),sub_zero]
  simp_rw [e]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,bit_sum,sub_div,
    div_self (count_pos _).ne',lowerTail,C_eq]

theorem estimate_error {N k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (h : ℕ) {B z : ℝ} {d : ℕ} (hb : 1 < B) (hd : degree B z (h+1) ≤ d)
    (hu : ∀ w, SAW (N*k) w → (R N k h w:ℝ) ≤ B) :
    |estimate N k h B d - (1 - lowerTail N k h)| ≤ error z (h+1) := by
  rw [estimate_eq,tail_eq,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (count_pos _),
    div_le_iff₀ (count_pos _),mul_comm (error _ _),← nsmul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ ?_)
  intro w hw
  have hw' := mem_space.mp hw
  rw [← rich_iff hN hk hw']
  exact detector_error hb (by positivity) hd (hu w hw')

theorem tail_sum (N k : ℕ) :
    mean N k = ∑ h ∈ range k, (1 - lowerTail N k h) := by
  simp only [mean_formula,lowerTail,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    mul_one,← Finset.sum_div,Nat.cast_sum,C_total]

end
end MarbleWalk.Approx
