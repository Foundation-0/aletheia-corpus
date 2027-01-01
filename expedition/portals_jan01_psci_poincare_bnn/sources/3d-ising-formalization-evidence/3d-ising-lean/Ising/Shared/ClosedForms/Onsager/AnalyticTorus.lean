import Ising.Shared.ClosedForms.Onsager.AnalyticDefs

/-!
# Torus integrals of polynomials in the couplings and the angles

For a polynomial `R(t, z)` in the couplings `t` with Laurent-polynomial coefficients in the angle
variables `z_j = e^{iθ_j}`:

* `onsager_an_sum_terms`: `R = Σ_{(e, b)} R_{e,b} t^e z^b`, a finite sum of monomials;
* `onsager_an_eval_eq_sum`: the same expansion of the value `R(t, e^{iθ})`;
* `onsager_an_integral_character`: `∫_{[0,2π]^m} e^{i ⟨b, θ⟩} dθ = (2π)^m [b = 0]`;
* `onsager_an_integral_eval`: `(2π)^{-m} ∫ R(t, e^{iθ}) dθ = Σ_e R_{e,0} t^e`;
* `onsager_an_sum_norm_coeff_pow_le`: the majorant bound
  `Σ_e |(R^k)_{e,0}| s^e ≤ (Σ_{(e,b)} |R_{e,b}| s^e)^k` for `s ≥ 0`.
-/

open MeasureTheory Finset

namespace Ising3D

variable {n m : ℕ}

/-- The finite set of exponent pairs `(e, b)` of the monomials `t^e z^b` occurring in `R`. -/
noncomputable def onsager_an_terms (R : MvPolynomial (Fin n) (onsager_Angle m)) :
    Finset (Σ _ : Fin n →₀ ℕ, Fin m →₀ ℤ) :=
  R.support.sigma fun e ↦ (R.coeff e).coeff.support

/-- The coefficient `R_{e,b}` of the monomial `t^e z^b` in `R`, for `x = (e, b)`. -/
noncomputable def onsager_an_tc (R : MvPolynomial (Fin n) (onsager_Angle m))
    (x : Σ _ : Fin n →₀ ℕ, Fin m →₀ ℤ) : ℂ :=
  (R.coeff x.1).coeff x.2

/-- The majorant `Σ_{(e, b)} |R_{e,b}| s^e` of `R` at the nonnegative couplings `s`. -/
noncomputable def onsager_an_major (R : MvPolynomial (Fin n) (onsager_Angle m))
    (s : Fin n → ℝ) : ℝ :=
  ∑ x ∈ onsager_an_terms R, ‖onsager_an_tc R x‖ * ∏ d, s d ^ x.1 d

/-- The expansion `R = Σ_{(e, b)} R_{e,b} t^e z^b` into monomials. -/
theorem onsager_an_sum_terms (R : MvPolynomial (Fin n) (onsager_Angle m)) :
    ∑ x ∈ onsager_an_terms R,
      MvPolynomial.monomial x.1 (AddMonoidAlgebra.single x.2 (onsager_an_tc R x)) = R := by
  rw [onsager_an_terms, Finset.sum_sigma]
  conv_rhs => rw [MvPolynomial.as_sum R]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  dsimp only [onsager_an_tc]
  rw [← map_sum]
  congr 1
  exact AddMonoidAlgebra.sum_coeff_single (R.coeff e)

/-- The value of the character `z^b` at the angles `θ` is `exp(i Σ_j b_j θ_j)`. -/
theorem onsager_an_character_apply (θ : Fin m → ℝ) (b : Fin m →₀ ℤ) :
    onsager_character θ (Multiplicative.ofAdd b) =
      Complex.exp (Complex.I * ∑ j, ((b j : ℤ) : ℂ) * (θ j : ℂ)) :=
  rfl

/-- The characters take values on the unit circle. -/
theorem onsager_an_norm_character (θ : Fin m → ℝ) (b : Fin m →₀ ℤ) :
    ‖onsager_character θ (Multiplicative.ofAdd b)‖ = 1 := by
  rw [onsager_an_character_apply]
  have h : Complex.I * ∑ j, ((b j : ℤ) : ℂ) * (θ j : ℂ) =
      ((∑ j, ((b j : ℤ) : ℝ) * θ j : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- A character is a continuous function of the angles. -/
theorem onsager_an_continuous_character (b : Fin m →₀ ℤ) :
    Continuous fun θ : Fin m → ℝ ↦ onsager_character θ (Multiplicative.ofAdd b) := by
  simp only [onsager_an_character_apply]
  fun_prop

/-- The value of a monomial: `(t^e z^b a)(t, e^{iθ}) = a e^{i⟨b, θ⟩} t^e`. -/
theorem onsager_an_eval_monomial (e : Fin n →₀ ℕ) (b : Fin m →₀ ℤ) (a : ℂ) (t : Fin n → ℝ)
    (θ : Fin m → ℝ) :
    onsager_eval (MvPolynomial.monomial e (AddMonoidAlgebra.single b a)) t θ =
      a * onsager_character θ (Multiplicative.ofAdd b) * ∏ d, (t d : ℂ) ^ e d := by
  rw [onsager_eval, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  simp [AddMonoidAlgebra.lift_single]

/-- The value `R(t, e^{iθ}) = Σ_{(e, b)} R_{e,b} e^{i⟨b, θ⟩} t^e`. -/
theorem onsager_an_eval_eq_sum (R : MvPolynomial (Fin n) (onsager_Angle m)) (t : Fin n → ℝ)
    (θ : Fin m → ℝ) :
    onsager_eval R t θ = ∑ x ∈ onsager_an_terms R,
      onsager_an_tc R x * onsager_character θ (Multiplicative.ofAdd x.2) *
        ∏ d, (t d : ℂ) ^ x.1 d := by
  conv_lhs => rw [← onsager_an_sum_terms R]
  rw [onsager_eval, MvPolynomial.eval₂_sum]
  exact Finset.sum_congr rfl fun x _ ↦ onsager_an_eval_monomial _ _ _ t θ

/-- The evaluation is multiplicative on powers. -/
theorem onsager_an_eval_pow (R : MvPolynomial (Fin n) (onsager_Angle m)) (k : ℕ)
    (t : Fin n → ℝ) (θ : Fin m → ℝ) :
    onsager_eval (R ^ k) t θ = onsager_eval R t θ ^ k :=
  MvPolynomial.eval₂_pow _ _

/-- The evaluation commutes with subtracting `1`. -/
theorem onsager_an_eval_sub_one (R : MvPolynomial (Fin n) (onsager_Angle m)) (t : Fin n → ℝ)
    (θ : Fin m → ℝ) :
    onsager_eval (R - 1) t θ = onsager_eval R t θ - 1 := by
  rw [onsager_eval, onsager_eval, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one]

/-- The value `R(t, e^{iθ})` is a continuous function of the angles. -/
theorem onsager_an_continuous_eval (R : MvPolynomial (Fin n) (onsager_Angle m))
    (t : Fin n → ℝ) : Continuous fun θ : Fin m → ℝ ↦ onsager_eval R t θ := by
  simp_rw [onsager_an_eval_eq_sum]
  exact continuous_finsetSum _ fun x _ ↦
    (continuous_const.mul (onsager_an_continuous_character x.2)).mul continuous_const

/-- The bound `|R(t, e^{iθ})| ≤ Σ_{(e, b)} |R_{e,b}| |t|^e`. -/
theorem onsager_an_norm_eval_le (R : MvPolynomial (Fin n) (onsager_Angle m)) (t : Fin n → ℝ)
    (θ : Fin m → ℝ) :
    ‖onsager_eval R t θ‖ ≤ onsager_an_major R fun d ↦ |t d| := by
  rw [onsager_an_eval_eq_sum, onsager_an_major]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ ↦ ?_))
  rw [norm_mul, norm_mul, onsager_an_norm_character, mul_one, norm_prod]
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs]

/-- `∫_0^{2π} e^{i k x} dx = 2π [k = 0]` for an integer `k`. -/
theorem onsager_an_integral_exp_int (k : ℤ) :
    ∫ x in Set.Icc 0 (2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by positivity)]
  split_ifs with hk
  · subst hk
    simp
  · rw [integral_exp_mul_complex (by simp [hk, Complex.I_ne_zero])]
    have h : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- `∫_{[0,2π]^m} e^{i ⟨b, θ⟩} dθ = (2π)^m [b = 0]`. -/
theorem onsager_an_integral_character (b : Fin m →₀ ℤ) :
    ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
      onsager_character θ (Multiplicative.ofAdd b) =
      if b = 0 then (2 * Real.pi : ℂ) ^ m else 0 := by
  have h1 : ∀ θ : Fin m → ℝ, onsager_character θ (Multiplicative.ofAdd b) =
      ∏ j, Complex.exp (Complex.I * ((b j : ℤ) : ℂ) * (θ j : ℂ)) := by
    intro θ
    rw [onsager_an_character_apply, Finset.mul_sum, Complex.exp_sum]
    simp_rw [mul_assoc]
  simp_rw [h1]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod
      (f := fun j (x : ℝ) ↦ Complex.exp (Complex.I * ((b j : ℤ) : ℂ) * (x : ℂ)))]
  simp_rw [onsager_an_integral_exp_int]
  split_ifs with hb
  · subst hb
    simp
  · obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra h
      push Not at h
      exact hb (Finsupp.ext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- `(2π)^{-m} ∫_{[0,2π]^m} R(t, e^{iθ}) dθ = Σ_e R_{e,0} t^e`: the torus mean picks out the
constant term in the angles. -/
theorem onsager_an_integral_eval (R : MvPolynomial (Fin n) (onsager_Angle m)) (t : Fin n → ℝ) :
    ((2 * Real.pi : ℂ) ^ m)⁻¹ * ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
      onsager_eval R t θ = ∑ e ∈ R.support, (R.coeff e).coeff 0 * ∏ d, (t d : ℂ) ^ e d := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  simp_rw [onsager_an_eval_eq_sum]
  rw [integral_finsetSum]
  · simp_rw [integral_mul_const, integral_const_mul, onsager_an_integral_character]
    rw [Finset.mul_sum, onsager_an_terms, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [onsager_an_tc, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq']
    have h2 : ((2 * Real.pi : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by simp [Real.pi_ne_zero])
    split_ifs with h0
    · field_simp
    · rw [Finsupp.notMem_support_iff.mp h0]
      simp
  · intro x _
    exact ((continuous_const.mul (onsager_an_continuous_character x.2)).mul
      continuous_const).continuousOn.integrableOn_compact hK

end Ising3D
