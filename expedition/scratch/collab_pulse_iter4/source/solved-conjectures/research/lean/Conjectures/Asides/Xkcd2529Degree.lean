import Conjectures.Asides.Xkcd2529Early

/-! # The uniform degree bound

Put r = √(h/m). The square root of the line cap falls by at least a
factor r relative to our majorant at m. The logarithm in the degree
costs at most a factor r. Here z is the eighth root of log n.
-/

namespace MarbleWalk.Approx
noncomputable section

private theorem cap_scaled {k m h : ℕ} (hm : 0 < m) (hh : m ≤ h) (hk : h ≤ k) :
    cap k h * ((h:ℝ)/m) ≤ 6*((k:ℝ)/m) + 32*((k:ℝ)/m)^2/m := by
  have h₁ : (m:ℝ) ≤ h := Nat.cast_le.mpr hh
  have h₂ : (h:ℝ) ≤ k := Nat.cast_le.mpr hk
  have h₃ : 0 < h := hm.trans_le hh
  have e : cap k h * ((h:ℝ)/m) =
      4*((k:ℝ)/m) + 32*(k:ℝ)^2/(m*(h:ℝ)^2) + 2*((h:ℝ)/m) := by
    unfold cap
    field_simp
  have f : 32*((k:ℝ)/m)^2/m = 32*(k:ℝ)^2/(m*(m:ℝ)^2) := by field_simp
  have g : 32*(k:ℝ)^2/(m*(h:ℝ)^2) ≤ 32*(k:ℝ)^2/(m*(m:ℝ)^2) := by gcongr
  rw [e,f]
  linarith [div_le_div_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) m)]

private theorem numeric_cap {q m z n : ℝ} (hp : 0 < m) (hq : 0 ≤ q) (hz : 0 < z)
    (he : q*z^8 ≤ 16*n) (hm : z^6 ≤ 16*m) (hn : z^14 ≤ n) :
    (6*q+32*q^2/m) * z^22 ≤ (400*n)^2 := by
  have h : 0 ≤ n := (by positivity : 0 ≤ z^14).trans hn
  have f : q^2/m * z^22 ≤ 4096*n^2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [mul_le_mul (pow_le_pow_left₀ (by positivity) he 2) hm
      (by positivity) (sq_nonneg _)]
  rw [add_mul,mul_div_assoc,mul_assoc (32:ℝ)]
  linarith only [f,mul_le_mul he hn (by positivity) (by positivity),sq_nonneg n]

namespace Parameters
variable {N k m h : ℕ} {z : ℝ} (p : Parameters N k m z)
include p

theorem large_n : z^14 ≤ (N*k:ℕ) := by
  have h := pow_le_pow_left₀ (by positivity) p.root_le 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at h
  exact le_trans (pow_le_pow_right₀ p.z_one (by decide : 14 ≤ 8*2)) ((pow_mul _ _ _).le.trans h)

theorem cap_sqrt (hh : m ≤ h) (hk : h ≤ k) :
    Real.sqrt (cap k h) * Real.sqrt ((h:ℝ)/m) * z^11 ≤ 400*((N*k:ℕ):ℝ) := by
  have hz := p.z_pos
  have hm : 0 < m := lt_of_lt_of_le (by decide) p.m_two
  have hq : ((k:ℝ)/m)*z^8 ≤ 16*((N*k:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left p.lower (Nat.cast_nonneg (α := ℝ) k)]
  have e := numeric_cap (by positivity) (by positivity) hz hq p.m_large p.large_n
  have hc : 0 ≤ cap k h := zero_le_one.trans (cap_gt k h).le
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,Real.sq_sqrt hc,
    Real.sq_sqrt (by positivity),← pow_mul]
  exact (mul_le_mul_of_nonneg_right (cap_scaled hm hh hk) (by positivity)).trans e

theorem log_price (hh : m ≤ h) :
    z + 2*Real.log (h+1:ℝ) + Real.log 8 ≤ 32*z*Real.sqrt ((h:ℝ)/m) := by
  let r := Real.sqrt ((h:ℝ)/m)
  have hz := p.z_pos
  have hm : 0 < m := lt_of_lt_of_le (by decide) p.m_two
  have hr : 1 ≤ r := by
    exact Real.one_le_sqrt.mpr (by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast hh)
  have hp : 0 < r := by linarith
  have h₀ : 1 ≤ (h:ℝ) := by exact_mod_cast hm.trans_le hh
  have he : (h:ℝ)+1 ≤ 2*m*r^2 := by
    rw [show r^2 = (h:ℝ)/m from Real.sq_sqrt (by positivity),
      mul_assoc,mul_div_cancel₀ _ (by positivity)]
    linarith
  have e := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity)
    (by positivity),Real.log_pow] at e
  have a := Real.log_le_log (by positivity) p.m_le_power
  rw [Real.log_pow] at a
  push_cast at a e
  change _ ≤ 32*z*r
  have h₁ : z ≤ z*r := le_mul_of_one_le_right hz.le hr
  have h₂ : r ≤ z*r := le_mul_of_one_le_left hp.le p.z_one
  linarith [Real.log_le_sub_one_of_pos hz,Real.log_le_sub_one_of_pos hp,p.z_one,
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]

theorem degree_bound (hh : m ≤ h) (hk : h < k) :
    (order z k h:ℝ)*z^10 ≤ 6401*((N*k:ℕ):ℝ) := by
  have hz := p.z_pos
  have he₁ := Real.log_nonneg (by simp : 1 ≤ (h:ℝ)+1)
  have he₂ := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 8)
  have e := Nat.ceil_lt_add_one (show
      0 ≤ Real.sqrt (cap k h)/2*(z+2*Real.log (h+1:ℝ)+Real.log 8) by positivity)
  apply (mul_le_mul_of_nonneg_right e.le (pow_nonneg hz.le 10)).trans
  have t := mul_le_mul_of_nonneg_left (p.log_price hh)
    (show 0 ≤ Real.sqrt (cap k h)/2*z^10 by positivity)
  have b : z^10 ≤ (N*k:ℕ) := (pow_le_pow_right₀ p.z_one (by decide : 10 ≤ 14)).trans p.large_n
  linarith only [p.cap_sqrt hh hk.le,t,b]

end Parameters
end
end MarbleWalk.Approx
