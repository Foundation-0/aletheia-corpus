import Erdos1183.CleanDensity
import Erdos1183.CleanFraction

/-!
Dimensions for one row and its exact entrance expectations. The lower
scale bound is elementary. A later asymptotic application can impose
stronger scale growth without changing the finite row lemmas.
-/
namespace Erdos1183.Near.Schedule
noncomputable section

structure Scale (J i s : ℕ) (R : ℝ) : Prop where
  large : Large i
  epoch : J ≤ i
  mass : 4096*(i:ℝ) ≤ R
  slow : R ≤ 2^(i/4096)
  length_lo : (2:ℝ)^i ≤ 2*(s:ℝ)
  length_hi : (s:ℝ) ≤ 4*2^i

def mean (J i s : ℕ) (R : ℝ) : ℕ → ℝ
  | 0 => Zrate J * s
  | j+1 => density R i j * s

def gate (J i : ℕ) (R : ℝ) : ℕ → ℝ
  | 0 => firstRate J R i
  | j+1 => rate i (group i) (j+1)

def quota (J i s : ℕ) (R : ℝ) : ℕ → ℕ
  | 0 => zcut (mean J i s R 0)
  | j+1 => cutoff i (j+1) (mean J i s R (j+1))

def excess (R : ℝ) (i : ℕ) := ⌈R * i^2⌉₊

namespace Scale
variable {J i s j : ℕ} {R : ℝ} (v : Scale J i s R)

include v

theorem pos : 0 < R := lt_of_lt_of_le (by have := v.large.1; positivity) v.mass

theorem one : (1:ℝ) ≤ i := by exact_mod_cast v.large.1

theorem root : 8*(root4 i:ℝ) ≤ R := by
  have hh : root4 i ≤ i := (Nat.le_self_pow (by decide) _).trans (root4_upper v.large.sixteen)
  have he : (root4 i:ℝ) ≤ i := Nat.cast_le.mpr hh
  linarith only [he,v.mass,v.one]

theorem error_min : 3 ≤ quotaErrors R i := by
  have hi : 0 < (i:ℝ) := by exact_mod_cast v.large.1
  have he : (3:ℝ) ≤ R / (1024*i) := (le_div_iff₀ (by positivity)).mpr
    (by linarith only [v.mass,hi])
  have hh := Nat.floor_mono he
  norm_num at hh
  exact hh

theorem error_max : (quotaErrors R i:ℝ) ≤ R / (1024*i) := by
  have := v.pos
  exact Nat.floor_le (by positivity)

theorem error_short : quotaErrors R i ≤ excess R i := by
  have hu : R / (1024*i) ≤ R := div_le_self v.pos.le (by linarith only [v.one])
  have he := one_le_pow₀ v.one (n := 2)
  have hh := v.error_max.trans (hu.trans (le_mul_of_one_le_right v.pos.le he))
  exact Nat.cast_le.mp (hh.trans (Nat.le_ceil _))

theorem first : firstRate J R i ∈ Set.Icc (0:ℝ) 1 :=
  first_valid v.large v.epoch v.slow v.pos.le

theorem gate_valid (j : ℕ) : gate J i R j ∈ Set.Icc (0:ℝ) 1 := by
  cases j with
  | zero => exact v.first
  | succ j => exact rate_valid v.large.sixteen _ _

theorem transition (hj : j ≤ group i) :
    mean J i s R j * gate J i R j = mean J i s R (j+1) := by
  cases j with
  | zero =>
    rw [mean,gate,mean,mul_right_comm,base_transition]
  | succ j =>
    rw [mean,gate,mean,mul_right_comm,density_transition v.large.sixteen hj]

theorem final_mean : R*i^8/2 ≤ finalRate R i * s := by
  have := v.pos
  unfold finalRate
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left v.length_lo
    (by positivity : 0 ≤ R*i^8)]

theorem mean_lower (j : ℕ) : R*i^8/2 ≤ mean J i s R j := by
  have h (j : ℕ) : R*i^8/2 ≤ density R i j * s :=
    v.final_mean.trans (mul_le_mul_of_nonneg_right
      (final_le v.large.sixteen v.pos.le _) (Nat.cast_nonneg _))
  cases j with
  | succ j => exact h j
  | zero =>
    have hh := h 0
    rw [← base_transition J R i] at hh
    have he := mul_le_of_le_one_right (Zrate_pos J).le v.first.2
    exact hh.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

theorem mean_large (j : ℕ) : 400000*(i:ℝ) ≤ mean J i s R j := by
  have he : (16:ℝ) ≤ i := by exact_mod_cast v.large.sixteen
  have hh : (256:ℝ) ≤ (i:ℝ)^8 := (by norm_num : (256:ℝ) ≤ 16^8).trans
    (pow_le_pow_left₀ (by norm_num) he 8)
  linarith only [v.mean_lower j,v.mass,v.one,mul_le_mul_of_nonneg_left hh v.pos.le]

theorem z_large : 2000 ≤ mean J i s R 0 := by linarith only [v.mean_large 0,v.one]

theorem z_round : 80*(quota J i s R 0:ℝ) ≤ Zrate J*s :=
  zcut_upper (by linarith only [v.z_large])

omit v in
theorem quota_entry (j : ℕ) :
    beta i j * mean J i s R j ≤ quota J i s R j := by
  cases j with
  | zero => exact zcut_entry le_rfl
  | succ j => exact Nat.le_ceil _

theorem quota_drop (hj : j < group i) :
    (quota J i s R (j+1):ℝ) ≤ (1-slope i)*(beta i j * mean J i s R (j+1)) :=
  cutoff_drop v.large.1 (hj.trans_le (group_le v.large.1)) (v.mean_large _)

theorem quota_rate (hj : j ≤ group i) {c : ℕ} (hc : quota J i s R j ≤ c) :
    beta i j * mean J i s R (j+1) ≤ c * gate J i R j := by
  rw [← v.transition hj,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((quota_entry j).trans (Nat.cast_le.mpr hc))
    (v.gate_valid _).1

end Scale
end
end Erdos1183.Near.Schedule
