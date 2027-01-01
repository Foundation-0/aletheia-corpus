import Erdos1183.CleanRates

/-!
Integer rounding at the first short mask. Quota indices run from 1
for the W-only entry through the group number for the penultimate
mask. The supermask has its own much larger fraction.
-/
namespace Erdos1183.Near.Schedule
open Finset
noncomputable section

variable {i j b c : ℕ} {M Z : ℝ}

def beta (i j : ℕ) : ℝ := (1 - j/(2*(i:ℝ))) / 100000

def slope (i : ℕ) : ℝ := 1 / (4*(i:ℝ))

def cutoff (i j : ℕ) (M : ℝ) : ℕ := ⌈beta i j * M⌉₊

def zcut (Z : ℝ) : ℕ := ⌈Z / 100⌉₊

theorem zcut_upper (hz : 400 ≤ Z) : 80*(zcut Z:ℝ) ≤ Z := by
  have h₀ : 0 ≤ Z := by linarith
  have hu : (zcut Z:ℝ) < Z/100+1 := Nat.ceil_lt_add_one (by positivity)
  linarith only [hu,hz]

theorem zcut_entry (hc : zcut Z ≤ c) : beta i 0 * Z ≤ c := by
  have he : Z/100 ≤ (c:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  simp only [beta,Nat.cast_zero,zero_div,sub_zero]
  linarith only [he,Nat.cast_nonneg (α := ℝ) c]

theorem zcut_keep (hz : 2000 ≤ Z) (hc : zcut Z ≤ c) {d : ℕ} (hd : d ≤ 2) :
    9*Z/1000 ≤ ((c-d:ℕ):ℝ) := by
  have he : Z/100 ≤ (c:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hc)
  have hf : (d:ℝ) ≤ 2 := by exact_mod_cast hd
  have hg : (c:ℝ) ≤ ((c-d:ℕ):ℝ) + d := by
    exact_mod_cast (show c ≤ c-d+d by omega)
  linarith only [he,hf,hg,hz]

theorem slope_bounds (hi : 0 < i) : 0 ≤ slope i ∧ slope i ≤ 1 := by
  have he : (1:ℝ) ≤ i := by exact_mod_cast hi
  unfold slope
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem beta_small (i j : ℕ) : beta i j ≤ 1/100000 := by
  have he : (0:ℝ) ≤ j/(2*(i:ℝ)) := by positivity
  unfold beta
  linarith only [he]

theorem beta_large (hi : 0 < i) (hj : j ≤ i) : 1/200000 ≤ beta i j := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hj' : (j:ℝ) ≤ i := by exact_mod_cast hj
  have he : (j:ℝ)/(2*i) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr
    (by linarith only [hj'])
  unfold beta
  linarith only [he]

theorem beta_drop (hi : 0 < i) (j : ℕ) :
    1/(400000*(i:ℝ)) ≤ (1-slope i)*beta i j - beta i (j+1) := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have h₀ : beta i j - beta i (j+1) = 1/(200000*(i:ℝ)) := by
    unfold beta
    push_cast
    field_simp
    ring
  have h₁ := mul_le_mul_of_nonneg_left (beta_small i j) (slope_bounds hi).1
  have h₂ : slope i * (1/100000) = 1/(400000*(i:ℝ)) := by
    unfold slope
    field_simp
    ring
  have h₃ : 1/(200000*(i:ℝ)) = 2*(1/(400000*(i:ℝ))) := by
    field_simp
    ring
  linarith only [h₀,h₁,h₂,h₃]

theorem cutoff_upper (hi : 0 < i) (hj : j ≤ i) (hm : 100000 ≤ M) :
    (cutoff i j M:ℝ) ≤ M/50000 := by
  have hm₀ : 0 ≤ M := by linarith
  have hu := (Nat.ceil_lt_add_one (mul_nonneg
    (le_trans (by norm_num) (beta_large hi hj)) hm₀)).le
  refine hu.trans ?_
  linarith only [hm,mul_le_mul_of_nonneg_right (beta_small i j) hm₀]

theorem cutoff_drop (hi : 0 < i) (hj : j+1 ≤ i) (hm : 400000*(i:ℝ) ≤ M) :
    (cutoff i (j+1) M:ℝ) ≤ (1-slope i)*(beta i j * M) := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hm₀ : 0 ≤ M := le_trans (by positivity) hm
  have hu := (Nat.ceil_lt_add_one (mul_nonneg
    (le_trans (by norm_num) (beta_large hi hj)) hm₀)).le
  have h₀ : 1 ≤ 1/(400000*(i:ℝ))*M := by
    rw [one_div,inv_mul_eq_div]
    exact (one_le_div (by positivity)).mpr hm
  refine hu.trans ?_
  linarith only [h₀,mul_le_mul_of_nonneg_right (beta_drop hi j) hm₀]

end
end Erdos1183.Near.Schedule
