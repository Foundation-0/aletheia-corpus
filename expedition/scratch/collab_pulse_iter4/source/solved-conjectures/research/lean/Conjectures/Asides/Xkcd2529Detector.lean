import Conjectures.Asides.Xkcd2529Chebyshev
import Conjectures.Asides.Xkcd2529Risk

/-! # A certified pointwise error at every positive threshold -/

namespace MarbleWalk.Approx
noncomputable section

def error (z t : ℝ) := Real.exp (-z) / (4*t^2)

def degree (B z t : ℝ) := ⌈Real.sqrt B / 2 * (z + 2*Real.log t + Real.log 8)⌉₊

def detector (B : ℝ) (d : ℕ) (x : ℝ) := 1 - T (arg B x) d / T (arg B 0) d

theorem T_pos {B : ℝ} (h : 1 < B) (d : ℕ) : 0 < T (arg B 0) d := by
  have := (Real.exp_pos _).trans_le (T_large h d)
  linarith

theorem detector_zero {B : ℝ} (h : 1 < B) (d : ℕ) : detector B d 0 = 0 := by
  rw [detector,div_self (T_pos h d).ne',sub_self]

theorem degree_ok {B t z : ℝ} {d : ℕ} (h : 1 < B) (ht : 0 < t)
    (hd : degree B z t ≤ d) : 1 ≤ error z t * T (arg B 0) d := by
  have hb : 0 < Real.sqrt B := Real.sqrt_pos.mpr (by linarith)
  have h₁ : Real.sqrt B / 2 * (z+2*Real.log t+Real.log 8) ≤ d :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hd)
  have h₂ : Real.exp z * t^2 * 8 ≤ 2 * T (arg B 0) d := by
    apply le_trans _ (T_large h d)
    conv => lhs; rhs; rw [← Real.exp_log (by norm_num : (0:ℝ)<8)]
    rw [← Real.exp_log (pow_pos ht 2),← Real.exp_add,← Real.exp_add,Real.log_pow,Real.exp_le_exp,
      le_div_iff₀ hb]
    push_cast
    linarith
  rw [error,Real.exp_neg]
  field_simp
  linarith

theorem detector_error {B t z : ℝ} {d x : ℕ} (h : 1 < B) (ht : 0 < t)
    (hd : degree B z t ≤ d) (hx : (x:ℝ) ≤ B) :
    |detector B d x - bit (0 < x)| ≤ error z t := by
  by_cases hp : 0 < x
  · have ha : |arg B x| ≤ 1 := by
      have hx' : 1 ≤ (x:ℝ) := by exact_mod_cast hp
      have hb : 0 < B-1 := by linarith
      rw [arg,abs_le,le_div_iff₀ hb,div_le_iff₀ hb]
      constructor <;> linarith
    rw [detector,bit_true hp,sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,
      abs_of_pos (T_pos h d),div_le_iff₀ (T_pos h d)]
    exact (T_small ha d).trans (degree_ok h ht hd)
  rw [bit_false hp,Nat.eq_zero_of_not_pos hp,Nat.cast_zero,detector_zero h,sub_zero,abs_zero]
  exact div_nonneg (Real.exp_pos _).le (by positivity)

theorem sum_error (z : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range k, error z ((i:ℝ)+1) ≤ Real.exp (-z)/2 := by
  let f (i : ℕ) := Real.exp (-z) / (2*(i+1))
  have e (i : ℕ) : error z (i+1) ≤ f i - f (i+1) := by
    unfold error f
    push_cast
    field_simp
    linarith [Nat.cast_nonneg (α := ℝ) i]
  apply (Finset.sum_le_sum fun i _ => e i).trans
  rw [Finset.sum_range_sub']
  simp only [f,Nat.cast_zero,zero_add,mul_one]
  exact sub_le_self _ (by positivity)

end
end MarbleWalk.Approx
