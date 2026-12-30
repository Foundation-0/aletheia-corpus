import PCurvature.Units.GaussDworkTraceFormula.DecayingSeries
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.WellKnown

noncomputable section
namespace PCurvatureTheory.Diag.Gauss
open PowerSeries Finset
variable {p : ℕ} [hp : Fact p.Prime] {π : ℂ_[p]}

def expo (π : ℂ_[p]) : ℂ_[p]⟦X⟧ := rescale π (exp _)

def moment (π : ℂ_[p]) (n : ℕ) : ℂ_[p] := (n.factorial : ℂ_[p]) / (-π) ^ n

theorem coeff_exponentialSeries (n : ℕ) : coeff n (expo π) = π ^ n / (n.factorial : ℂ_[p]) := by simp [expo, div_eq_mul_inv]

@[simp] theorem constantCoeff_expSeries₄ : constantCoeff (expo π) = 1 := by simpa using coeff_exponentialSeries (π := π) 0

theorem expSeries_mul_neg (π : ℂ_[p]) : expo π * expo (-π) = 1 := by simp [expo, exp_mul_exp_eq_exp_add]

theorem derivative_expSeries₄ : derivative (expo π) = C π * expo π := by
  ext n
  have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) n
  simp only [coeff_derivative, coeff_C_mul, coeff_exponentialSeries, Nat.factorial_succ, pow_succ]; push_cast; field_simp

theorem norm_nat {n : ℕ} (hn : n ≠ 0) : ‖(n : ℂ_[p])‖ = (p : ℝ)⁻¹ ^ padicValNat p n := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 hn)]; simp

theorem norm_prime : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by simp [norm_nat hp.out.ne_zero]

theorem norm_prime_lt : ‖(p : ℂ_[p])‖ < 1 := norm_prime.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

variable (hπ : π ^ (p - 1) = -p)
include hπ

theorem pi_ne : π ≠ 0 := by
  rintro rfl; simp [Nat.sub_ne_zero_of_lt hp.out.one_lt, hp.out.ne_zero] at hπ

theorem pi_lt : ‖π‖ < 1 := lt_of_pow_lt_pow_left₀ (p - 1) zero_le_one (by simpa [← norm_pow, hπ] using norm_prime_lt)

theorem pi_pow : ‖π‖ ^ (p - 1) = (p : ℝ)⁻¹ := by rw [← norm_pow, hπ, norm_neg, norm_prime]

theorem norm_coeff_expSeries_eq_pow_digits_sum (n : ℕ) : ‖coeff n (expo π)‖ = ‖π‖ ^ (p.digits n).sum := by
  rw [coeff_exponentialSeries, norm_div, norm_nat n.factorial_ne_zero, ← pi_pow hπ, ← pow_mul, sub_one_mul_padicValNat_factorial,
    div_eq_iff (by simp [pi_ne hπ]), ← pow_add, Nat.add_sub_cancel' (Nat.digit_sum_le p n), norm_pow]

theorem decay_expSeries : Decay 1 (expo π) := fun n => by
  rw [norm_coeff_expSeries_eq_pow_digits_sum hπ, one_pow]; exact pow_le_one₀ (norm_nonneg _) (pi_lt hπ).le

theorem norm_moment (n : ℕ) : ‖moment π n‖ ≤ p * n + 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [moment]
  have h := List.sum_le_length_nsmul (p.digits n) (p - 1) fun x hx => Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.out.one_lt hx)
  have := pi_ne hπ
  calc _ = ‖coeff n (expo π)‖⁻¹ := by simp [moment, coeff_exponentialSeries]
    _ ≤ (‖π‖ ^ ((p.digits n).length * (p - 1)))⁻¹ :=
      inv_anti₀ (by positivity) (norm_coeff_expSeries_eq_pow_digits_sum hπ n ▸ pow_le_pow_of_le_one (norm_nonneg _) (pi_lt hπ).le h)
    _ ≤ _ := by
      rw [pow_mul', pi_pow hπ, inv_pow, inv_inv]
      exact_mod_cast Nat.le_succ_of_le (Nat.base_pow_length_digits_le p n hp.out.one_lt hn)

theorem summable_moment {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun n => r ^ n * ‖moment π n‖ :=
  (((summable_pow_mul_geometric_of_norm_lt_one 1 ((Real.norm_of_nonneg h0).trans_lt h1)).mul_left (p : ℝ)).add
    (summable_geometric_of_lt_one h0 h1)).of_nonneg_of_le (fun n => by positivity) fun n => by grw [norm_moment hπ]; linarith

omit hπ in
theorem val_le {k : ℕ} (h1 : 1 < k) (hk : k ≠ p) : k + 2 * p * ((p - 1) * padicValNat p k) ≤ 2 * p * (k - 1) := by
  have h2 := hp.out.two_le
  have h : p * padicValNat p k ≤ k := (Nat.mul_le_pow hp.out.ne_one _).trans (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)
  by_cases hd : p ∣ k
  · have : 2 * p ≤ k := by by_contra! h; exact hk (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd h)
    zify [h1.le, hp.out.one_le] at h this h2 ⊢; nlinarith
  · rw [padicValNat.eq_zero_of_not_dvd hd]; zify [h1.le] at h1 h2 ⊢; nlinarith

theorem exists_theta : ∃ θ, Over θ ∧ θ * expand p (NeZero.ne p) (expo π) = expo π := by
  have h2 := hp.out.two_le
  have h0 := pi_ne hπ
  obtain ⟨r, r0, hr⟩ : ∃ r > (0 : ℝ), r ^ (2 * p) = ‖π‖ := ⟨_, by positivity, Real.rpow_inv_natCast_pow (norm_nonneg π) (by omega)⟩
  have r1 : r < 1 := lt_of_pow_lt_pow_left₀ (2 * p) zero_le_one (by simpa [hr] using pi_lt hπ)
  let g : ℂ_[p]⟦X⟧ := mk fun k => if 1 < k ∧ k ≠ p then -π ^ (k - 1) / (k : ℂ_[p]) else 0
  let G : ℂ_[p]⟦X⟧ := rescale π (mk 1)
  have g0 : constantCoeff g = 0 := by simp [g]
  have hs := HasSubst.of_constantCoeff_zero' g0
  have hg : Decay r g := fun k => by
    rw [coeff_mk]; split_ifs with h
    · rw [norm_div, norm_neg, norm_pow, norm_nat (by omega), ← pi_pow hπ, ← pow_mul, ← hr, div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul, ← pow_add]
      exact pow_le_pow_of_le_one r0.le r1.le (val_le h.1 h.2)
    · rw [norm_zero]; positivity
  have hG : Decay r G := fun k => by
    simpa [G] using pow_le_pow_left₀ (norm_nonneg π) (hr ▸ pow_le_of_le_one r0.le r1.le (by omega)) k
  have G1 : G * (1 - C π * X) = 1 := by simpa [rescale_X] using congrArg (rescale π) (mk_one_mul_one_sub_eq_one ℂ_[p])
  have dG : derivative G = C π * G ^ 2 := by rw [Derivation.leibniz_of_mul_eq_one _ G1]; simp [mul_comm]
  have dg : derivative g = 1 - (p : ℂ_[p]⟦X⟧) * X ^ (p - 1) - G := by
    ext m
    have := Nat.cast_add_one_ne_zero (R := ℂ_[p]) m
    simp only [coeff_derivative, g, G, coeff_mk, map_sub, coeff_one, ← map_natCast (C (R := ℂ_[p])), coeff_C_mul_X_pow, coeff_rescale]
    split_ifs <;> first | omega | (subst_vars; simp [hπ, this])
  have df : derivative (subst g (expo π)) = C π * subst g (expo π) * derivative g := by
    rw [derivative_subst hs, derivative_expSeries₄, ← smul_eq_C_mul, subst_smul hs, smul_eq_C_mul]
  have f0 : constantCoeff (subst g (expo π)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' hs, finsum_eq_single _ 0] <;> simp +contextual [g0]
  refine ⟨G * subst g (expo π), ⟨r, r1, hG.mul ((decay_expSeries hπ).subst hg hs)⟩, mul_right_cancel₀ (right_ne_zero_of_mul_eq_one (expSeries_mul_neg π)) ?_⟩
  refine derivative.ext ?_ (by simp [f0]; simp [G, ← coeff_zero_eq_constantCoeff_apply])
  simp only [Derivation.leibniz, smul_eq_mul, df, dg, dG, deriv_expand, derivative_expSeries₄, map_mul, expand_C, map_neg]; ring

variable {θ : ℂ_[p]⟦X⟧} {q : ℕ} {hq : q ≠ 0} (hθ : Over θ) (h : θ * expand q hq (expo π) = expo π)
include hθ h

theorem value_theta {τ : ℂ_[p]} (h1 : ‖τ‖ ≤ 1) (hτ : τ ^ q = τ) : value θ τ ^ p = 1 := by
  have o (z : ℂ_[p]) (hz : ‖z‖ = ‖π‖) : Over (expo z ^ p) := ⟨_, norm_prime_lt (p := p), fun m => by
    rw [expo, ← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, mul_comm, ← rescale_rescale, coeff_rescale, norm_mul, norm_pow, ← expo]
    exact mul_le_of_le_one_right (by positivity) (by simpa [coeff_exponentialSeries, hz] using decay_expSeries hπ m)⟩
  have h2 := value_mul (o π rfl) (o _ (norm_neg π)) h1
  have h3 := value_mul (hθ.pow p) ((o π rfl).expand hq) h1
  rw [← mul_pow, expSeries_mul_neg, one_pow, value_one] at h2
  rw [value_expand, hτ, value_pow hθ h1, map_pow, ← mul_pow, h] at h3
  exact (mul_eq_right₀ (left_ne_zero_of_mul_eq_one h2.symm)).1 h3.symm

theorem hasSum_moment (k a : ℕ) (hk : a + k + 1 = q) : HasSum (fun j => coeff (q * j + a) θ * moment π j) (q * moment π k) := by
  have h0 := pi_ne hπ
  have succ (j : ℕ) : π * moment π (j + 1) = -(j + 1) * moment π j := by
    simp only [moment, Nat.factorial_succ, pow_succ]; push_cast; field_simp
  have s (a : ℕ) : Summable fun j => coeff (q * j + a) θ * moment π (j + 1) := by
    obtain ⟨r, r1, hr⟩ := hθ
    have r0 := hr.nonneg
    have hr' := hr.mono (le_max_left r 2⁻¹)
    have r1' : max r 2⁻¹ < 1 := max_lt r1 two_inv_lt_one
    refine .of_norm_bounded (((summable_nat_add_iff 1).2 (summable_moment hπ hr'.nonneg r1')).mul_left 2) fun j => ?_
    grw [norm_mul, hr' _, pow_le_pow_of_le_one hr'.nonneg r1'.le (by nlinarith : j ≤ q * j + a), pow_succ]
    nth_grw 3 [← le_max_right r 2⁻¹]; linarith
  have ode : derivative θ + C (q * π) * (X ^ (q - 1) * θ) = C π * θ := by
    refine mul_right_cancel₀ (b := expand q hq (expo π)) (fun e => by simpa using congrArg constantCoeff e) ?_
    have d := congrArg derivative h
    simp only [Derivation.leibniz, smul_eq_mul, deriv_expand, derivative_expSeries₄, map_mul, expand_C, map_natCast] at d ⊢
    linear_combination d - C π * h
  have step (a : ℕ) {z : ℂ_[p]} (hz : HasSum (fun j => (q - (a + 1 : ℕ) : ℂ_[p]) * (coeff (q * j + (a + 1)) θ * moment π j)) z) :
      HasSum (fun j => coeff (q * j + a) θ * moment π j) (q * coeff a (X ^ (q - 1) * θ) - z / π) := by
    have u := (s (a + 1)).hasSum
    have v := HasSum.zero_add (f := fun j => coeff (q * j + a) (X ^ (q - 1) * θ) * moment π j) (u.congr_fun fun j => by
      rw [show q * (j + 1) + a = q * j + (a + 1) + (q - 1) by grind, coeff_X_pow_mul])
    convert ((v.sub u).mul_left (q : ℂ_[p])).sub (hz.div_const π) using 1
    · ext j
      have e := congrArg (coeff (q * j + a)) ode
      simp only [map_add, coeff_derivative, coeff_C_mul, add_assoc] at e
      push_cast at e ⊢; field_simp
      linear_combination q * coeff (q * j + (a + 1)) θ * succ j - moment π j * e
    · simp [moment]
  induction k generalizing a with
  | zero =>
    have c : constantCoeff θ = 1 := by simpa using congrArg constantCoeff h
    convert step a (z := 0) (by rw [show a + 1 = q from hk]; simpa using hasSum_zero) using 1
    simp [← hk, moment, coeff_X_pow_mul', c]
  | succ k ih =>
    convert step a ((ih (a + 1) (by omega)).mul_left _) using 1
    rw [coeff_X_pow_mul', ite_eq_right (by omega), ← hk]; push_cast
    apply mul_left_cancel₀ h0
    rw [mul_left_comm, succ]; field_simp; ring

end PCurvatureTheory.Diag.Gauss
