import Erdos1183.CleanRates

/-! Finite bills for later trials, live erasures, and one-level promotion. -/
namespace Erdos1183.Near.Schedule
open Finset
open scoped Classical
noncomputable section

variable {i t d D n : ℕ} {R : ℝ}

theorem sum_future {f : ℕ → ℝ}
    (hf : ∀ j < n, f j ≤ 1 / (256 * (((j+1:ℕ):ℝ)+1)^2)) :
    ∑ j ∈ range n, f j ≤ 1/256 := by
  let B := fun j : ℕ => -(1:ℝ)/(256*((j:ℝ)+1))
  calc
    _ ≤ ∑ j ∈ range n, (B (j+1)-B j) := by
      refine sum_le_sum fun j hj => (hf j (mem_range.mp hj)).trans ?_
      unfold B
      rw [Nat.cast_add,Nat.cast_one]
      field_simp
      linarith
    _ ≤ _ := by
      rw [sum_range_sub]
      have he : B n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
      simpa only [show B 0 = -(1:ℝ)/256 by simp [B]] using
        (show B n - B 0 ≤ 1/256 from by
          rw [show B 0 = -(1:ℝ)/256 by simp [B]]
          linarith only [he])

theorem later_rates (hi : 16 ≤ i) (hD : 256*(D+1)^2 ≤ root4 i)
    (group : ℕ → ℕ) (h : ℕ)
    (he : ∀ j < n, group (i+(j+1)) ≤ h+1 → j+1 ≤ D) :
    ∑ j ∈ range n, rate (i+(j+1)) (group (i+(j+1))) h ≤ 1/256 := by
  refine sum_future ?_
  intro j hj
  simpa only [Nat.add_sub_cancel_left] using
    late_rate (t := i+(j+1)) (a := group (i+(j+1))) (h := h) hi (by omega) hD
      (fun hx => by rw [Nat.add_sub_cancel_left]; exact he j hj hx)

theorem live_bill (hD : 256*(D+1)^2 ≤ root4 i) (hR : (root4 i:ℝ) ≤ R) :
    (D:ℝ)*trigger R i ≤ R / (128*((D:ℝ)+1)) := by
  have h₀ := root4_pos i
  have h₁ : 0 ≤ R := h₀.le.trans hR
  have h₂ : (trigger R i:ℝ) ≤ 2*(R/root4 i) := by
    have h₃ : 1 ≤ R / root4 i := (one_le_div h₀).mpr hR
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ R/root4 i)).le.trans
      (by linarith only [h₃])
  refine (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg D)).trans ?_
  have h₄ : 256*((D:ℝ)+1)^2 ≤ root4 i := by exact_mod_cast hD
  field_simp
  calc
    _ ≤ 256*((D:ℝ)+1)^2*R := by nlinarith only [h₁,mul_nonneg (Nat.cast_nonneg D) h₁]
    _ ≤ _ := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right h₄ h₁

def promotionCredit (R : ℝ) (t : ℕ) : ℝ := R / (4*(root4 t:ℝ)^2)

theorem promotion_credit (hit : i ≤ t) (hR : 8*(root4 i:ℝ) ≤ R) :
    promotionCredit R t ≤ ((trigger R i - 4:ℕ):ℝ) * ((1/(root4 t:ℝ))/2) := by
  have hi := root4_pos i
  have ht := root4_pos t
  have h₀ : 8 ≤ R / root4 i := (le_div_iff₀ hi).mpr hR
  have h₁ : R / root4 i ≤ (trigger R i:ℝ) := Nat.le_ceil _
  have h₂ : 4 ≤ trigger R i := by
    have h : (4:ℝ) ≤ trigger R i := by linarith only [h₀,h₁]
    exact_mod_cast h
  have h₃ : R / root4 t ≤ R / root4 i :=
    div_le_div_of_nonneg_left (by linarith only [hi,hR]) hi
      (Nat.cast_le.mpr (root4_mono hit))
  have h₄ : R / root4 t / 2 ≤ ((trigger R i - 4:ℕ):ℝ) := by
    rw [Nat.cast_sub h₂,Nat.cast_ofNat]
    linarith only [h₀,h₁,h₃]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₄
    (show 0 ≤ (1/(root4 t:ℝ))/2 by positivity))
  unfold promotionCredit
  exact le_of_eq (by field_simp; ring)

theorem promotion_fits (hi : 16 ≤ i) (ht : i ≤ t) (hl : t ≤ 2*i) (hr : 0 ≤ R) :
    (allowance (quotaErrors R i) d:ℝ) ≤ promotionCredit R t / 2 := by
  have hi₀ : 0 < (i:ℝ) := Nat.cast_pos.mpr (by omega)
  have ht₀ := root4_pos t
  have hq : (quotaErrors R i:ℝ) ≤ R / (1024*i) := Nat.floor_le (by positivity)
  refine (Nat.cast_le.mpr (allowance_upper _ _)).trans (hq.trans ?_)
  unfold promotionCredit
  rw [div_div]
  apply div_le_div_of_nonneg_left hr (by positivity)
  have h₁ : (root4 t:ℝ)^2 ≤ 2*i := by exact_mod_cast (root4_sq (hi.trans ht)).trans hl
  linarith only [h₁,hi₀]

end
end Erdos1183.Near.Schedule
