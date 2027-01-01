import Erdos1183.CleanEvidence
import Erdos1183.CleanMarginal
import Erdos1183.CleanWordRepeat

/-!
Numerical discharge of the different classes of next-row prices.
The fresh anchored case keeps the arithmetic gain. A shortage pays
the full missing fast period. Repetitions use the appropriate count
at the original, completely identified, or newly promoted prefix.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {α : Type*} {T : Finset α} {w : α → Price} {q i N D : ℕ} {u R L M : ℝ}

def Paid (w : α → Price) (T : Finset α) (u : ℝ) :=
  ∑ j ∈ T, (w j).upper ≤ Real.exp (-u)

theorem exp_bits (n : ℕ) : Real.exp ((n:ℝ)/2) ≤ 2^n := by
  have h : Real.exp (1/2) ≤ 2 :=
    (exp_small_linear (by norm_num) le_rfl).trans (by norm_num)
  simpa only [← Real.exp_nat_mul,show (n:ℝ)*(1/2) = n/2 by ring] using
    pow_le_pow_left₀ (Real.exp_pos _).le h n

theorem small_actual (hr : R ≤ 128*q) (hm : M ≤ 2^q) :
    M * Real.exp (R/128) ≤ 2^(3*q) := by
  have he : R/128 ≤ ((2*q:ℕ):ℝ)/2 := by push_cast; linarith only [hr]
  have h := (Real.exp_le_exp.mpr he).trans (exp_bits _)
  refine (mul_le_mul hm h (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [← pow_add,show q+2*q = 3*q by omega]

theorem bits_paid (hu : 2*u ≤ 3*q) : (1/2:ℝ)^(3*q) ≤ Real.exp (-u) := by
  have he : u ≤ ((3*q:ℕ):ℝ)/2 := by push_cast; linarith only [hu]
  rw [one_div,inv_pow,Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le (Real.exp_pos _)
    ((Real.exp_le_exp.mpr he).trans (exp_bits _))

namespace Paid

theorem count (hT : T.card ≤ N) (hm : 0 ≤ M)
    (hs : N*M ≤ Real.exp (L-u)) (hw : ∀ j ∈ T, (w j).upper ≤ M*Real.exp (-L)) :
    Paid w T u := by
  refine (sum_le_sum hw).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hm).trans hs)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,show L-u + -L = -u by ring]

theorem ordinary (hT : T.card ≤ N) (hs : (N:ℝ) ≤ Real.exp (L-u))
    (hw : ∀ j ∈ T, (w j).upper ≤ Real.exp (-L)) : Paid w T u :=
  count hT zero_le_one (by simpa only [mul_one] using hs)
    (fun j hj => by simpa only [one_mul] using hw j hj)

theorem coarse (hT : T.card ≤ N) (hs : (N:ℝ) ≤ Real.exp (coarseLoss R i-u))
    (hw : ∀ j ∈ T, w j = .original R i ∨ w j = .now R i i) : Paid w T u := by
  apply ordinary hT hs
  intro j hj
  rcases hw j hj with he|he <;> simp [he,Price.upper,Price.base,presentLoss]

theorem current (hT : T.card ≤ N) (hs : (N:ℝ) ≤ Real.exp (fineLoss R i-u))
    (hw : ∀ j ∈ T, ∃ t, i < t ∧ w j = .now R i t) : Paid w T u := by
  apply ordinary hT hs
  intro j hj
  obtain ⟨t,ht,he⟩ := hw j hj
  simp [he,Price.upper,Price.base,presentLoss,ht.ne]

theorem promotion (hT : T.card ≤ N)
    (hs : (N:ℝ) * i^2 ≤ Real.exp (extraLoss R i-u))
    (hw : ∀ j ∈ T, ∃ d ≤ i^2, w j = .raised R i d) : Paid w T u := by
  refine count hT (by positivity : (0:ℝ) ≤ i^2) hs ?_
  intro j hj
  obtain ⟨d,hd,he⟩ := hw j hj
  simp only [he,Price.upper,Price.base]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (Real.exp_pos _).le

theorem shortage (hD : 0 < D) (hT : T.card ≤ D*N)
    (hs : (N:ℝ)*2^(q+1) ≤ Real.exp (coarseLoss R i-u))
    (hw : ∀ j ∈ T, ∃ s, w j = .short R i s ∧ (D:ℝ) ≤ (2:ℝ)^s * 2^(q+1)) :
    Paid w T u := by
  have hd : (0:ℝ) < D := by exact_mod_cast hD
  refine count (L := coarseLoss R i) hT (by positivity : (0:ℝ) ≤ 2^(q+1) / D) ?_ ?_
  · rw [Nat.cast_mul]
    refine le_trans ?_ hs
    exact le_of_eq (by field_simp)
  intro j hj
  obtain ⟨s,he,hl⟩ := hw j hj
  simp only [he,Price.upper,Price.base]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [one_div,inv_pow,← one_div]
  exact (div_le_div_iff₀ (by positivity) hd).mpr (by simpa only [one_mul,mul_one,mul_comm] using hl)

end Paid
end
end Erdos1183.Near.Schedule
