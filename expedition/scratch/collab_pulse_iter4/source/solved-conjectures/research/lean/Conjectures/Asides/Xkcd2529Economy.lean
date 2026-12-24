import Conjectures.Asides.Xkcd2529Degree
import Conjectures.Asides.Xkcd2529Grouped

/-! # A uniform choice between exact set grouping and moment estimates -/

namespace MarbleWalk.Approx
open Filter Finset MarbleWalk.Polynomial
noncomputable section

theorem tuple_count (n j : ℕ) (hn : 3 ≤ n) :
    (Fintype.piFinset (fun _ : Fin j => axes n)).card ≤ n^(8*j) := by
  have s : (Icc (-(n:ℤ)) n).card = 2*n+1 := by rw [Int.card_Icc];omega
  have e : 2*n+1 ≤ n^2 := by nlinarith
  have v : (vertices n).card ≤ n^4 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_product,s,show 4 = 2*2 by decide,pow_mul,sq (n^2)]
    exact Nat.mul_le_mul e e
  have a : (axes n).card ≤ n^8 := by
    refine card_image_le.trans ((card_filter_le _ _).trans ?_)
    rw [card_product,show 8 = 4*2 by decide,pow_mul,sq (n^4)]
    exact Nat.mul_le_mul v v
  rw [Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left a _

theorem group_count {z : ℝ} {N k : ℕ} (hz : 2 ≤ z)
    (he : z^8 = Real.log (N*k:ℕ)) (hN : 0 < N) (hl : z^2 ≤ N) :
    ((Grouping.sets N k).card:ℝ) ≤
      Real.exp (4*((N*k:ℕ):ℝ)*Real.log (Real.log (N*k:ℕ))/z^2) := by
  let r := (N:ℝ)/z^2
  have hp : 0 < z := by linarith
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr hl
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have er : r*z^2 = N := div_mul_cancel₀ _ (by positivity)
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have gz : 1/2 ≤ Real.log z := by
    apply le_trans _ (Real.log_le_log (by norm_num) hz)
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  have h : Real.log ((N:ℝ)+1) ≤ 16*r*Real.log z := by
    have e := Real.log_le_log (by positivity)
      (show (N:ℝ)+1 ≤ 2*r*z^2 by rw [mul_assoc,er];linarith)
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_pow] at e
    push_cast at e
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),Real.log_le_sub_one_of_pos hr',
      mul_le_mul_of_nonneg_left gz hr'.le,
      mul_le_mul_of_nonneg_right hr (show 0 ≤ Real.log z by linarith)]
  have x := Nat.cast_le (α := ℝ) |>.mpr (Grouping.displacement_bound hN k)
  apply x.trans
  rw [← Real.exp_log (by positivity : 0 < (↑((N+1)^(2*k):ℕ):ℝ)),Real.exp_le_exp,
    ← he,Nat.cast_pow,Real.log_pow,Real.log_pow,le_div_iff₀ (by positivity)]
  push_cast
  have y := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*(k:ℝ)*z^2 by positivity)
  linear_combination y + 32*(k:ℝ)*Real.log z * er

def tableSize (n j : ℕ) := (Fintype.piFinset (fun _ : Fin j => axes n)).card

theorem Parameters.table_bound {N k m h j : ℕ} {z : ℝ}
    (p : Parameters N k m z) (hh : m ≤ h) (hk : h < k) (hj : j ≤ order z k h) :
    (tableSize (N*k) j:ℝ) ≤ Real.exp (51208*((N*k:ℕ):ℝ)/z^2) := by
  have hz := p.z_pos
  have hn : 3 ≤ N*k := by
    have := (pow_le_pow_left₀ (by norm_num) p.large 14).trans p.large_n
    exact_mod_cast (show (3:ℝ) ≤ (N*k:ℕ) by linarith)
  refine (Nat.cast_le (α := ℝ) |>.mpr (tuple_count (N*k) j hn)).trans ?_
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj)
    (pow_nonneg hz.le 10)).trans (p.degree_bound hh hk)
  have hp : 0 < (↑(N*k:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos p.Npos p.kpos
  rw [Nat.cast_pow,← Real.exp_log (by positivity : 0 < (↑(N*k:ℕ):ℝ)^(8*j)),
    Real.log_pow,Real.exp_le_exp,← p.power,le_div_iff₀ (by positivity),Nat.cast_mul]
  norm_num
  push_cast at h
  linarith

end
end MarbleWalk.Approx
