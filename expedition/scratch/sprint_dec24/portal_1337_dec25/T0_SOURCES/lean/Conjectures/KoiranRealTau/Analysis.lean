import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-!
# Derivatives of `1 / (1 + exp (exp t))`

Poles of `g z = 1 / (1 + exp (exp z))`, a bound away from them, and the asymptotic
formula for high derivatives of `g` near the logarithm of an odd multiple of `π`.
-/

namespace KoiranRealTau

open Complex

noncomputable section

/-- The odd multiple `(2j+1)π`. -/
def r (j : ℕ) : ℝ := (2 * j + 1) * Real.pi

/-- The real part of the `j`-th column of poles. -/
def c (j : ℕ) : ℝ := Real.log (r j)

/-- Spacing of the columns of poles. -/
def δ (j : ℕ) : ℝ := c (j + 1) - c j

/-- The height of the closest rows of poles. -/
def A : ℝ := Real.pi / 2

/-- The denominator. -/
def D (z : ℂ) : ℂ := 1 + exp (exp z)

/-- The function whose derivatives oscillate. -/
def g (z : ℂ) : ℂ := (D z)⁻¹

lemma r_pos (j : ℕ) : 0 < r j := by
  unfold r; have := Real.pi_pos; positivity

lemma δ_eq (j : ℕ) : δ j = Real.log ((2 * j + 3) / (2 * j + 1)) := by
  have hπ := Real.pi_ne_zero
  have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  have e : 2 * ((j + 1 : ℕ) : ℝ) + 1 = 2 * j + 3 := by push_cast; ring
  unfold δ c r
  rw [e, Real.log_mul h3 hπ, Real.log_mul h1 hπ, Real.log_div h3 h1]
  ring

lemma δ_lower (j : ℕ) : 2 / (2 * (j : ℝ) + 3) ≤ δ j := by
  rw [δ_eq]
  have h := Real.one_sub_inv_le_log_of_pos
    (x := (2 * (j : ℝ) + 3) / (2 * j + 1)) (by positivity)
  refine le_trans (le_of_eq ?_) h
  have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  have : (2 * (j : ℝ) + 3) ≠ 0 := by positivity
  rw [inv_div]; field_simp; ring

lemma δ_pos (j : ℕ) : 0 < δ j :=
  lt_of_lt_of_le (by positivity) (δ_lower j)

lemma δ_upper (j : ℕ) : δ j ≤ 2 / (2 * (j : ℝ) + 1) := by
  rw [δ_eq]
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  have : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

lemma δ_le {j : ℕ} (hj : 1 ≤ j) : δ j ≤ 2 / 3 := by
  refine (δ_upper j).trans ?_
  have : (1 : ℝ) ≤ j := by exact_mod_cast hj
  gcongr
  linarith

lemma δ_anti {i j : ℕ} (h : i ≤ j) : δ j ≤ δ i := by
  rw [δ_eq, δ_eq]
  refine Real.log_le_log (by positivity) ?_
  have h' : (i : ℝ) ≤ j := by exact_mod_cast h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma c_mono : Monotone c := by
  refine monotone_nat_of_le_succ fun j => ?_
  have := δ_pos j
  unfold δ at this; linarith

/-- `g` is bounded by the inverse distance to its poles. -/
lemma norm_g_le {z : ℂ} {d : ℝ} (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (hfar : ∀ p, D p = 0 → d ≤ ‖z - p‖) : ‖g z‖ ≤ d⁻¹ := by
  rw [g, norm_inv]
  refine inv_anti₀ hd ?_
  by_contra hlt
  push Not at hlt
  set u := D z with hu
  have hu2 : ‖u‖ ≤ 1 / 2 := hlt.le.trans hd2
  have h1u : (1 : ℂ) - u ≠ 0 := by
    intro h
    have : u = 1 := by linear_combination -h
    rw [this, norm_one] at hu2
    norm_num at hu2
  have hexp : exp (exp z) = exp (log (1 - u) + (Real.pi : ℂ) * I) := by
    rw [exp_add, exp_log h1u, exp_pi_mul_I, hu, D]; ring
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 hexp
  set p : ℂ := (Real.pi : ℂ) * I + l * (2 * Real.pi * I) with hp
  set w := log (1 - u) with hw
  have hwn : ‖w‖ ≤ 3 / 2 * ‖u‖ := by
    have h := norm_log_one_add_half_le_self (z := -u) (by rwa [norm_neg])
    rwa [norm_neg, ← sub_eq_add_neg] at h
  have hpn : 3 ≤ ‖p‖ := by
    have e : p = ((2 * l + 1 : ℤ) : ℂ) * ((Real.pi : ℂ) * I) := by
      rw [hp]; push_cast; ring
    rw [e, norm_mul, norm_mul, norm_I, mul_one, norm_intCast, norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have h1 : (1 : ℝ) ≤ |((2 * l + 1 : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |2 * l + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    nlinarith [Real.pi_gt_three]
  have hp0 : p ≠ 0 := by
    intro h; rw [h, norm_zero] at hpn; linarith
  set q := w / p with hq
  have hqn : ‖q‖ ≤ ‖u‖ / 2 := by
    rw [hq, norm_div, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg u]
  have hqn2 : ‖q‖ ≤ 1 / 2 := by linarith [norm_nonneg u]
  have h1q : (1 : ℂ) + q ≠ 0 := by
    intro h
    have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hqn2
    norm_num at hqn2
  have hez : exp z = p * (1 + q) := by
    rw [hq, mul_add, mul_one, mul_div_cancel₀ _ hp0, hl, hp]; ring
  have hpole : D (z - log (1 + q)) = 0 := by
    have e : exp (z - log (1 + q)) = p := by
      rw [exp_sub, exp_log h1q, hez, mul_div_cancel_right₀ _ h1q]
    have e2 : exp p = -1 := by
      rw [hp, exp_add, exp_pi_mul_I, exp_int_mul_two_pi_mul_I, mul_one]
    rw [D, e, e2]; ring
  have h := hfar _ hpole
  rw [sub_sub_cancel] at h
  have := norm_log_one_add_half_le_self hqn2
  linarith [norm_nonneg u]

/-- Every pole is high up or lies in one of the two closest rows. -/
lemma pole_cases {p : ℂ} (h : D p = 0) :
    3 * Real.pi / 2 ≤ |p.im| ∨ ∃ k : ℕ, p.re = c k ∧ (p.im = A ∨ p.im = -A) := by
  have h1 : exp (exp p) = exp ((Real.pi : ℂ) * I) := by
    rw [exp_pi_mul_I]; rw [D] at h; linear_combination h
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1 h1
  have he : exp p = ((2 * l + 1 : ℤ) : ℂ) * Real.pi * I := by
    rw [hl]; push_cast; ring
  set k : ℕ := if 0 ≤ l then l.toNat else (-l - 1).toNat with hk
  have habs : |((2 * l + 1 : ℤ) : ℝ)| = 2 * k + 1 := by
    have : |2 * l + 1| = 2 * (k : ℤ) + 1 := by
      rw [hk]
      split
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_neg (by omega)]; omega
    exact_mod_cast this
  have hnorm : Real.exp p.re = r k := by
    rw [← norm_exp, he, norm_mul, norm_mul, norm_I, mul_one, norm_intCast, habs, norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, r]
  have hre : p.re = c k := by rw [c, ← hnorm, Real.log_exp]
  have hcos : Real.cos p.im = 0 := by
    have h2 : (exp p).re = 0 := by
      rw [he]; simp [mul_re, mul_im]
    rw [exp_re] at h2
    exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.1 hcos
  have hπ := Real.pi_pos
  by_cases hm1 : m = 0
  · exact Or.inr ⟨k, hre, Or.inl (by rw [hm, hm1, A]; push_cast; ring)⟩
  by_cases hm2 : m = -1
  · exact Or.inr ⟨k, hre, Or.inr (by rw [hm, hm2, A]; push_cast; ring)⟩
  refine Or.inl ?_
  have : (3 : ℤ) ≤ |2 * m + 1| := by
    rcases le_or_gt 0 m with h | h
    · rw [abs_of_nonneg (by omega)]; omega
    · rw [abs_of_neg (by omega)]; omega
  have : (3 : ℝ) ≤ |2 * (m : ℝ) + 1| := by exact_mod_cast this
  rw [hm, abs_div, abs_mul, abs_of_pos hπ, abs_two]
  gcongr

/-- Radius of the Cauchy circle. -/
def R (j : ℕ) : ℝ := Real.sqrt (A ^ 2 + δ j ^ 2 / 4)

/-- Distance from the centre `t` to the two enclosed poles. -/
def ρ (j : ℕ) (t : ℝ) : ℝ := Real.sqrt ((t - c j) ^ 2 + A ^ 2)

/-- The enclosed pole in the upper half plane. -/
def zp (j : ℕ) : ℂ := (c j : ℂ) + (A : ℂ) * I

/-- The enclosed pole in the lower half plane. -/
def zm (j : ℕ) : ℂ := (c j : ℂ) - (A : ℂ) * I

lemma A_pos : 0 < A := by unfold A; positivity

lemma A_bounds : 3 / 2 < A ∧ A < 8 / 5 := by
  unfold A
  constructor <;> linarith [Real.pi_gt_three, Real.pi_lt_d2]

lemma R_sq (j : ℕ) : R j ^ 2 = A ^ 2 + δ j ^ 2 / 4 := Real.sq_sqrt (by positivity)

lemma ρ_sq (j : ℕ) (t : ℝ) : ρ j t ^ 2 = (t - c j) ^ 2 + A ^ 2 := Real.sq_sqrt (by positivity)

lemma R_pos (j : ℕ) : 0 < R j := by
  have := A_pos
  unfold R; positivity

lemma ρ_pos (j : ℕ) (t : ℝ) : 0 < ρ j t := by
  have := A_pos
  unfold ρ; positivity

lemma R_le {j : ℕ} (hj : 1 ≤ j) : R j ≤ 17 / 10 := by
  have h1 := R_sq j
  have h2 := δ_le hj
  have h3 := δ_pos j
  have h4 := A_bounds
  have h5 := R_pos j
  nlinarith

lemma ρ_sq_le {j : ℕ} {t η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) : ρ j t ^ 2 ≤ R j ^ 2 - η * δ j ^ 2 / 4 := by
  rw [ρ_sq, R_sq]
  have h1 : (t - c j) ^ 2 ≤ ((1 - η) * δ j / 2) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  nlinarith [mul_nonneg (mul_nonneg hη.le (by linarith : 0 ≤ 1 - η)) (sq_nonneg (δ j))]

lemma norm_sub_pole {t : ℝ} {p : ℂ} {k : ℕ} (hre : p.re = c k) (him : p.im = A ∨ p.im = -A) :
    ‖(t : ℂ) - p‖ = ρ k t := by
  rw [Complex.norm_def, normSq_apply, ρ]
  congr 1
  rcases him with h | h <;> simp [hre, h] <;> ring

lemma far_column {j k : ℕ} {t η : ℝ}
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) (hk : k ≠ j) : (1 + η) * δ j / 2 ≤ |t - c k| := by
  rw [abs_le] at ht
  rcases lt_or_gt_of_ne hk with h | h
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have h1 : c k ≤ c i := c_mono (by omega)
    have h2 : δ (i + 1) ≤ δ i := δ_anti (by omega)
    have h3 : δ i = c (i + 1) - c i := rfl
    refine le_trans ?_ (le_abs_self _)
    linarith [ht.1]
  · have h1 : c (j + 1) ≤ c k := c_mono (by omega)
    have h3 : δ j = c (j + 1) - c j := rfl
    refine le_trans ?_ (neg_le_abs _)
    linarith [ht.2]

/-- Every pole keeps a distance `η δ²/16` from the Cauchy circle. -/
lemma circle_far {j : ℕ} {t η : ℝ} (hj : 1 ≤ j) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) {z : ℂ} (hz : ‖z - t‖ = R j) {p : ℂ} (hp : D p = 0) :
    η * δ j ^ 2 / 16 ≤ ‖z - p‖ := by
  have hR := R_le hj
  have hR0 := R_pos j
  have hδ := δ_le hj
  have hδ0 := δ_pos j
  have hsmall : η * δ j ^ 2 ≤ 2 / 9 := by
    have : δ j ^ 2 ≤ 4 / 9 := by nlinarith
    nlinarith
  rcases pole_cases hp with h | ⟨k, hre, him⟩
  · have h1 : |z.im| ≤ R j := by
      rw [← hz]
      simpa using abs_im_le_norm (z - t)
    have h2 : |p.im| - |z.im| ≤ ‖z - p‖ := by
      have := abs_im_le_norm (z - p)
      rw [sub_im] at this
      have := abs_sub_abs_le_abs_sub p.im z.im
      rw [abs_sub_comm p.im z.im] at this
      linarith
    linarith [Real.pi_gt_three]
  · have hpt := norm_sub_pole (t := t) hre him
    by_cases hk : k = j
    · subst hk
      have h1 : R k ≤ ‖z - p‖ + ρ k t := by
        rw [← hz, ← hpt, norm_sub_rev (t : ℂ) p]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 := ρ_sq_le hη hη2 ht
      have h3 := ρ_pos k t
      have h4 : ρ k t ≤ R k := by
        have : ρ k t ^ 2 ≤ R k ^ 2 := by nlinarith [sq_nonneg (δ k)]
        exact (pow_le_pow_iff_left₀ h3.le hR0.le two_ne_zero).1 this
      have h5 : η * δ k ^ 2 / 16 ≤ R k - ρ k t := by
        have : (R k - ρ k t) * (R k + ρ k t) ≤ (R k - ρ k t) * 4 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith
      linarith
    · have h1 : ρ k t ≤ ‖z - p‖ + R j := by
        rw [← hz, ← hpt, norm_sub_rev z (t : ℂ), add_comm]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h2 := far_column ht hk
      have h3 := ρ_pos k t
      have h4 : R j ^ 2 + η * δ j ^ 2 / 2 ≤ ρ k t ^ 2 := by
        rw [R_sq, ρ_sq]
        have : ((1 + η) * δ j / 2) ^ 2 ≤ (t - c k) ^ 2 := by
          rw [← sq_abs (t - c k)]
          exact pow_le_pow_left₀ (by positivity) h2 2
        nlinarith [sq_nonneg (η * δ j)]
      have h5 : R j + η * δ j ^ 2 / 8 ≤ ρ k t := by
        have h6 : (R j + η * δ j ^ 2 / 8) ^ 2 ≤ ρ k t ^ 2 := by
          have : 0 ≤ η * δ j ^ 2 := by positivity
          nlinarith
        exact (pow_le_pow_iff_left₀ (by positivity) h3.le two_ne_zero).1 h6
      have : 0 ≤ η * δ j ^ 2 := by positivity
      linarith

lemma D_differentiable : Differentiable ℂ D :=
  (differentiable_exp.comp differentiable_exp).const_add 1

lemma D_hasDerivAt (z : ℂ) : HasDerivAt D (exp (exp z) * exp z) z :=
  ((hasDerivAt_exp z).cexp).const_add 1

lemma exp_zp (j : ℕ) : exp (zp j) = (r j : ℂ) * I := by
  have h : Real.exp (c j) = r j := Real.exp_log (r_pos j)
  rw [zp, exp_add, ← ofReal_exp, h, exp_mul_I, A]
  push_cast
  rw [Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

lemma exp_zm (j : ℕ) : exp (zm j) = -((r j : ℂ) * I) := by
  have h : Real.exp (c j) = r j := Real.exp_log (r_pos j)
  rw [zm, sub_eq_add_neg, exp_add, ← ofReal_exp, h, ← neg_mul, exp_mul_I, A]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]; ring

lemma exp_r_mul_I (j : ℕ) : exp ((r j : ℂ) * I) = -1 := by
  have e : (r j : ℂ) * I = (j : ℕ) * (2 * Real.pi * I) + Real.pi * I := by
    unfold r; push_cast; ring
  rw [e, exp_add, exp_nat_mul_two_pi_mul_I, exp_pi_mul_I, one_mul]

lemma D_zp (j : ℕ) : D (zp j) = 0 := by
  rw [D, exp_zp, exp_r_mul_I]; ring

lemma D_zm (j : ℕ) : D (zm j) = 0 := by
  rw [D, exp_zm, exp_neg, exp_r_mul_I]; norm_num

lemma D_deriv_zp (j : ℕ) : deriv D (zp j) = -((r j : ℂ) * I) := by
  rw [(D_hasDerivAt _).deriv, exp_zp, exp_r_mul_I]; ring

lemma D_deriv_zm (j : ℕ) : deriv D (zm j) = (r j : ℂ) * I := by
  rw [(D_hasDerivAt _).deriv, exp_zm, exp_neg, exp_r_mul_I]; norm_num

lemma zp_ne_zm (j : ℕ) : zp j ≠ zm j := by
  intro h
  have h' := congrArg Complex.im h
  simp [zp, zm] at h'
  linarith [A_pos]

/-- The regular part of `g` on the Cauchy disc. -/
lemma regular_part {j : ℕ} {t η : ℝ} (hj : 1 ≤ j) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) :
    ∃ h : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall (t : ℂ) (R j) ⊆ U ∧
      DifferentiableOn ℂ h U ∧ ∀ z, z ≠ zp j → z ≠ zm j →
        h z = g z - (I / r j) / (z - zp j) - (-I / r j) / (z - zm j) := by
  have h12 := zp_ne_zm j
  set S : ℂ → ℂ := dslope (dslope D (zp j)) (zm j) with hS
  have hSd : Differentiable ℂ S := by
    rw [← differentiableOn_univ, hS, differentiableOn_dslope Filter.univ_mem,
      differentiableOn_dslope Filter.univ_mem, differentiableOn_univ]
    exact D_differentiable
  have hT0 : dslope D (zp j) (zm j) = 0 := by
    rw [dslope_of_ne _ h12.symm, slope_def_field, D_zm, D_zp, sub_zero, zero_div]
  have hSz : ∀ z, z ≠ zp j → z ≠ zm j → S z = D z / ((z - zp j) * (z - zm j)) := by
    intro z h1 h2
    rw [hS, dslope_of_ne _ h2, slope_def_field, hT0, sub_zero, dslope_of_ne _ h1,
      slope_def_field, D_zp, sub_zero, div_div]
  have hSp : S (zp j) = -((r j : ℂ) * I) / (zp j - zm j) := by
    rw [hS, dslope_of_ne _ h12, slope_def_field, hT0, sub_zero, dslope_same, D_deriv_zp]
  have hSm : S (zm j) = (r j : ℂ) * I / (zm j - zp j) := by
    have hev : dslope D (zp j) =ᶠ[nhds (zm j)] fun z => D z / (z - zp j) := by
      filter_upwards [isOpen_ne.mem_nhds h12.symm] with z hz
      rw [dslope_of_ne _ hz, slope_def_field, D_zp, sub_zero]
    have hd : HasDerivAt (fun z => D z / (z - zp j))
        ((deriv D (zm j) * (zm j - zp j) - D (zm j) * 1) / (zm j - zp j) ^ 2) (zm j) :=
      (D_differentiable _).hasDerivAt.div ((hasDerivAt_id _).sub_const _)
        (sub_ne_zero.2 h12.symm)
    rw [hS, dslope_same, hev.deriv_eq, hd.deriv, D_zm, D_deriv_zm]
    have : zm j - zp j ≠ 0 := sub_ne_zero.2 h12.symm
    field_simp
    ring
  have hr : (r j : ℂ) ≠ 0 := ofReal_ne_zero.2 (r_pos j).ne'
  set U : Set ℂ := {z | S z ≠ 0} with hU
  have hUo : IsOpen U := isOpen_ne_fun hSd.continuous continuous_const
  have hp : zp j ∈ U := by
    show S (zp j) ≠ 0
    rw [hSp]
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero hr I_ne_zero)) (sub_ne_zero.2 h12)
  have hm : zm j ∈ U := by
    show S (zm j) ≠ 0
    rw [hSm]
    exact div_ne_zero (mul_ne_zero hr I_ne_zero) (sub_ne_zero.2 h12.symm)
  set N : ℂ → ℂ := fun z => (S z)⁻¹ - (I / r j) * (z - zm j) - (-I / r j) * (z - zp j) with hN
  have hNd : DifferentiableOn ℂ N U := by
    refine ((hSd.differentiableOn.inv fun z hz => hz).sub ?_).sub ?_
    · fun_prop
    · fun_prop
  have hNp : N (zp j) = 0 := by
    have : zp j - zm j ≠ 0 := sub_ne_zero.2 h12
    rw [hN]; dsimp only; rw [hSp]; field_simp [I_ne_zero]; rw [I_sq]; ring
  have hNm : N (zm j) = 0 := by
    have : zm j - zp j ≠ 0 := sub_ne_zero.2 h12.symm
    rw [hN]; dsimp only; rw [hSm]; field_simp [I_ne_zero]; rw [I_sq]; ring
  refine ⟨dslope (dslope N (zp j)) (zm j), U, hUo, ?_, ?_, ?_⟩
  · intro z hz
    by_cases h1 : z = zp j
    · rw [h1]; exact hp
    by_cases h2 : z = zm j
    · rw [h2]; exact hm
    show S z ≠ 0
    rw [hSz z h1 h2]
    refine div_ne_zero (fun hD => ?_) (mul_ne_zero (sub_ne_zero.2 h1) (sub_ne_zero.2 h2))
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hR := R_pos j
    rcases pole_cases hD with h | ⟨k, hre, him⟩
    · have h3 : |z.im| ≤ R j := by
        refine le_trans ?_ hz
        simpa using abs_im_le_norm (z - t)
      have := R_le hj
      linarith [Real.pi_gt_three]
    · have hzt := norm_sub_pole (t := t) hre him
      rw [norm_sub_rev] at hzt
      by_cases hk : k = j
      · subst hk
        rcases him with h | h
        · exact h1 (Complex.ext (by simp [zp, hre]) (by simp [zp, h]))
        · exact h2 (Complex.ext (by simp [zm, hre]) (by simp [zm, h]))
      · have h3 := far_column ht hk
        have h4 : R j ^ 2 < ρ k t ^ 2 := by
          rw [R_sq, ρ_sq]
          have : ((1 + η) * δ j / 2) ^ 2 ≤ (t - c k) ^ 2 := by
            rw [← sq_abs (t - c k)]
            have := δ_pos j
            exact pow_le_pow_left₀ (by positivity) h3 2
          have : δ j ^ 2 / 4 < ((1 + η) * δ j / 2) ^ 2 := by
            have := pow_pos (δ_pos j) 2
            nlinarith [mul_pos hη this, sq_nonneg (η * δ j)]
          linarith
        have h5 : R j < ρ k t := (pow_lt_pow_iff_left₀ hR.le (ρ_pos k t).le two_ne_zero).1 h4
        rw [← hzt] at h5
        linarith
  · rw [differentiableOn_dslope (hUo.mem_nhds hm), differentiableOn_dslope (hUo.mem_nhds hp)]
    exact hNd
  · intro z h1 h2
    have e1 : z - zp j ≠ 0 := sub_ne_zero.2 h1
    have e2 : z - zm j ≠ 0 := sub_ne_zero.2 h2
    have hNm' : dslope N (zp j) (zm j) = 0 := by
      rw [dslope_of_ne _ h12.symm, slope_def_field, hNm, hNp, sub_zero, zero_div]
    rw [dslope_of_ne _ h2, slope_def_field, hNm', sub_zero, dslope_of_ne _ h1,
      slope_def_field, hNp, sub_zero, hN]
    dsimp only
    rw [hSz z h1 h2, inv_div, g]
    field_simp

lemma iteratedDeriv_pole (a w x : ℂ) (n : ℕ) :
    iteratedDeriv n (fun z => a / (z - w)) x =
      a * ((-1) ^ n * n.factorial * (x - w) ^ (-1 - n : ℤ)) := by
  have e : (fun z : ℂ => a / (z - w)) = fun z => a * (fun y : ℂ => y⁻¹) (z - w) := by
    funext z; rw [div_eq_mul_inv]
  rw [e, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_sub_const n (fun y : ℂ => y⁻¹)]
  dsimp only
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv]

lemma contDiffAt_pole (a : ℂ) {w x : ℂ} (h : x ≠ w) (n : ℕ) :
    ContDiffAt ℂ n (fun z => a / (z - w)) x :=
  contDiffAt_const.div (contDiffAt_id.sub contDiffAt_const) (sub_ne_zero.2 h)

/-- Cauchy estimate for the derivative of `g` minus the two closest poles. -/
lemma deriv_estimate {j : ℕ} {t η : ℝ} (hj : 1 ≤ j) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) (n : ℕ) :
    ‖iteratedDeriv n g t
        - (I / r j) * ((-1) ^ n * n.factorial * ((t : ℂ) - zp j) ^ (-1 - n : ℤ))
        - (-I / r j) * ((-1) ^ n * n.factorial * ((t : ℂ) - zm j) ^ (-1 - n : ℤ))‖
      ≤ n.factorial * (48 / (η * δ j ^ 2)) / R j ^ n := by
  obtain ⟨h, U, hUo, hsub, hd, heq⟩ := regular_part hj hη hη2 ht
  have hR := R_pos j
  have hδ := δ_pos j
  have htp : (t : ℂ) ≠ zp j := by
    intro e
    have := congrArg Complex.im e
    simp [zp] at this
    linarith [A_pos]
  have htm : (t : ℂ) ≠ zm j := by
    intro e
    have := congrArg Complex.im e
    simp [zm] at this
    linarith [A_pos]
  have htU : (t : ℂ) ∈ U := hsub (Metric.mem_closedBall_self hR.le)
  have hhc : ContDiffAt ℂ n h t :=
    ((hd.analyticOnNhd hUo) _ htU).contDiffAt
  have hev : g =ᶠ[nhds (t : ℂ)] fun z =>
      h z + (I / r j) / (z - zp j) + (-I / r j) / (z - zm j) := by
    filter_upwards [isOpen_ne.mem_nhds htp, isOpen_ne.mem_nhds htm] with z h1 h2
    rw [heq z h1 h2]; ring
  have hsum : iteratedDeriv n g t = iteratedDeriv n h t
      + iteratedDeriv n (fun z => (I / r j) / (z - zp j)) t
      + iteratedDeriv n (fun z => (-I / r j) / (z - zm j)) t := by
    rw [hev.iteratedDeriv_eq,
      iteratedDeriv_fun_add (hhc.add (contDiffAt_pole _ htp n)) (contDiffAt_pole _ htm n),
      iteratedDeriv_fun_add hhc (contDiffAt_pole _ htp n)]
  rw [hsum, iteratedDeriv_pole, iteratedDeriv_pole]
  have e : ∀ x y z : ℂ, x + y + z - y - z = x := fun x y z => by ring
  rw [e]
  refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR ?_ ?_
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']
    exact hd.mono hsub
  · intro z hz
    rw [mem_sphere_iff_norm] at hz
    set d := η * δ j ^ 2 / 16 with hdd
    have hd0 : 0 < d := by positivity
    have hd2 : d ≤ 1 / 2 := by
      have := δ_le hj
      have : δ j ^ 2 ≤ 4 / 9 := by nlinarith
      rw [hdd]; nlinarith
    have hfar : ∀ p, D p = 0 → d ≤ ‖z - p‖ := fun p hp => circle_far hj hη hη2 ht hz hp
    have hzp : z ≠ zp j := by
      intro e'
      have := hfar _ (D_zp j)
      rw [e', sub_self, norm_zero] at this
      linarith
    have hzm : z ≠ zm j := by
      intro e'
      have := hfar _ (D_zm j)
      rw [e', sub_self, norm_zero] at this
      linarith
    have hr1 : 1 ≤ r j := by
      unfold r
      have : (0 : ℝ) ≤ j := j.cast_nonneg
      nlinarith [Real.pi_gt_three]
    have hpole : ∀ (a w : ℂ), ‖a‖ ≤ 1 → D w = 0 → ‖a / (z - w)‖ ≤ d⁻¹ := by
      intro a w ha hw
      rw [norm_div, ← one_div]
      exact div_le_div₀ zero_le_one ha hd0 (hfar w hw)
    have hI : ∀ a : ℂ, ‖a‖ = 1 → ‖a / (r j : ℂ)‖ ≤ 1 := by
      intro a ha
      rw [norm_div, ha, norm_real, Real.norm_eq_abs, abs_of_pos (r_pos j), one_div]
      exact inv_le_one_of_one_le₀ hr1
    rw [heq z hzp hzm]
    have h1 := norm_g_le hd0 hd2 hfar
    have h2 := hpole _ _ (hI I norm_I) (D_zp j)
    have h3 := hpole _ _ (hI (-I) (by rw [norm_neg, norm_I])) (D_zm j)
    have h4 : (48 : ℝ) / (η * δ j ^ 2) = d⁻¹ + d⁻¹ + d⁻¹ := by
      rw [hdd, inv_div]; ring
    rw [h4]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)

/-- The argument of the pole `zp j` as seen from `t`. -/
def θ (j : ℕ) (t : ℝ) : ℝ := Real.pi / 2 + Real.arctan ((t - c j) / A)

lemma zp_polar (j : ℕ) (t : ℝ) : zp j - t = (ρ j t : ℂ) * exp ((θ j t : ℂ) * I) := by
  have hA := A_pos
  set x := (t - c j) / A with hx
  have hρ : ρ j t = A * Real.sqrt (1 + x ^ 2) := by
    rw [ρ]
    have : (t - c j) ^ 2 + A ^ 2 = A ^ 2 * (1 + x ^ 2) := by
      rw [hx]; field_simp; ring
    rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hA.le]
  have hs : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  have hcos : ρ j t * Real.cos (θ j t) = c j - t := by
    rw [hρ, θ, ← hx, add_comm (Real.pi / 2), Real.cos_add_pi_div_two, Real.sin_arctan]
    field_simp
    rw [hx]; field_simp; ring
  have hsin : ρ j t * Real.sin (θ j t) = A := by
    rw [hρ, θ, ← hx, add_comm (Real.pi / 2), Real.sin_add_pi_div_two, Real.cos_arctan]
    field_simp
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  apply Complex.ext
  · simp [zp, hcos, -ofReal_cos, -ofReal_sin]
  · simp [zp, hsin, -ofReal_cos, -ofReal_sin]

lemma zm_polar (j : ℕ) (t : ℝ) : zm j - t = (ρ j t : ℂ) * exp (-((θ j t : ℂ) * I)) := by
  have h := congrArg (starRingEnd ℂ) (zp_polar j t)
  rw [map_mul, ← exp_conj, map_mul, map_sub, conj_ofReal, conj_ofReal, conj_ofReal, conj_I,
    mul_neg] at h
  have e : (starRingEnd ℂ) (zp j) = zm j := by
    simp [zp, zm, map_add, map_mul, conj_ofReal, conj_I, sub_eq_add_neg]
  rwa [e] at h

lemma polar_pow (p : ℝ) (φ : ℂ) (w x : ℂ) (h : w - x = p * exp φ) (n : ℕ) :
    (-1 : ℂ) ^ n * (x - w) ^ (-1 - n : ℤ) = -(((p : ℂ) ^ (n + 1))⁻¹ * exp (-((n + 1 : ℕ) * φ))) := by
  have e : (-1 - n : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  have e2 : x - w = -((p : ℂ) * exp φ) := by rw [← h]; ring
  have e3 : ((-1 : ℂ) ^ (n + 1))⁻¹ = (-1) ^ (n + 1) := by rw [← inv_pow, inv_neg_one]
  have e4 : (-1 : ℂ) ^ n * (-1) ^ (n + 1) = -1 := by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨n, by ring⟩
  rw [e, zpow_neg, zpow_natCast, e2, neg_pow (_ * _), mul_inv, e3, ← mul_assoc, e4, mul_pow,
    ← exp_nat_mul, mul_inv, ← exp_neg]
  ring

/-- The asymptotic formula for `g⁽ⁿ⁾(t)/n!`. -/
lemma main_estimate {j : ℕ} {t η : ℝ} (hj : 1 ≤ j) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (ht : |t - c j| ≤ (1 - η) * δ j / 2) (n : ℕ) :
    ‖iteratedDeriv n g t / n.factorial
        + ((2 * Real.sin ((n + 1 : ℕ) * θ j t) / (r j * ρ j t ^ (n + 1)) : ℝ) : ℂ)‖
      ≤ 48 / (η * δ j ^ 2) / R j ^ n := by
  have h := deriv_estimate hj hη hη2 ht n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hf' : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hr : (r j : ℂ) ≠ 0 := ofReal_ne_zero.2 (r_pos j).ne'
  have hρ : (ρ j t : ℂ) ≠ 0 := ofReal_ne_zero.2 (ρ_pos j t).ne'
  have hp := polar_pow _ _ _ _ (zp_polar j t) n
  have hm := polar_pow _ _ _ _ (zm_polar j t) n
  set ψ : ℂ := Complex.ofReal (((n + 1 : ℕ) : ℝ) * θ j t) with hψ
  have e1 : -(((n + 1 : ℕ) : ℂ) * ((θ j t : ℂ) * I)) = -ψ * I := by
    rw [hψ]; push_cast; ring
  have e2 : -(((n + 1 : ℕ) : ℂ) * (-((θ j t : ℂ) * I))) = ψ * I := by
    rw [hψ]; push_cast; ring
  rw [e1] at hp
  rw [e2] at hm
  have key : iteratedDeriv n g t
        - (I / r j) * ((-1) ^ n * n.factorial * ((t : ℂ) - zp j) ^ (-1 - n : ℤ))
        - (-I / r j) * ((-1) ^ n * n.factorial * ((t : ℂ) - zm j) ^ (-1 - n : ℤ))
      = (n.factorial : ℂ) * (iteratedDeriv n g t / n.factorial
        + ((2 * Real.sin ((n + 1 : ℕ) * θ j t) / (r j * ρ j t ^ (n + 1)) : ℝ) : ℂ)) := by
    have a1 : (-1 : ℂ) ^ n * n.factorial * ((t : ℂ) - zp j) ^ (-1 - n : ℤ)
        = n.factorial * ((-1) ^ n * ((t : ℂ) - zp j) ^ (-1 - n : ℤ)) := by ring
    have a2 : (-1 : ℂ) ^ n * n.factorial * ((t : ℂ) - zm j) ^ (-1 - n : ℤ)
        = n.factorial * ((-1) ^ n * ((t : ℂ) - zm j) ^ (-1 - n : ℤ)) := by ring
    have s : ((2 * Real.sin ((n + 1 : ℕ) * θ j t) / (r j * ρ j t ^ (n + 1)) : ℝ) : ℂ)
        = (exp (-ψ * I) - exp (ψ * I)) * I / (r j * (ρ j t : ℂ) ^ (n + 1)) := by
      rw [ofReal_div, ofReal_mul, ofReal_mul, ofReal_sin, ← hψ, ofReal_pow, ofReal_ofNat,
        Complex.two_sin]
    rw [a1, a2, hp, hm, s]
    field_simp
    ring
  rw [key, norm_mul, norm_natCast] at h
  refine le_of_mul_le_mul_left ?_ hf'
  rw [← mul_div_assoc]
  exact h

end

end KoiranRealTau
