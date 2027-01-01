import Ising.PaperI.Anisotropic.Transfer.Transfer

/-!
# The transfer matrix `T = C_G D exp W₀` in the variables `w` (audit entry NF0, as written)

`manuscript/ising_obstructions_combined.tex`, l.565-575: with `c_e = artanh w_e`,
`C_G(w) = ∏_e (1 - w_e²)^{1/2}` and `W₀ = Σ_e c_e X_e`, one has `T = C_G D exp W₀`. Here the
identity is stated literally in the variables `w`:

`∏_b (I + w_b X_b) = ∏_b (1 - w_b²)^{1/2} · exp(Σ_b artanh(w_b) X_b)`

as an identity of matrices of power series (`combQA_kernel_eq_w`, `combQA_transfer_eq_w`). The
series are `combQA_artanhS = Σ_{n odd} xⁿ/n` and `combQA_sqrtS = exp(½ log(1 - x²))`
(`CombQATransferDefs.lean`); they are identified by `combQA_artanhS_eq_log`
(`artanh x = ½ (log(1 + x) - log(1 - x))`) and `combQA_sqrtS_sq` (`((1 - x²)^{1/2})² = 1 - x²`,
constant coefficient `1`).

The two sets of variables are related by `w = tanh c`, `c = artanh w`
(`combQA_tanh_artanh`, `combQA_artanh_tanh`), and `sech(artanh w) = (1 - w²)^{1/2}`
(`combQA_sech_artanh`): the identity in the variables `c` is `combQA_transfer_eq_c`.

Proof. With `L₊ = log(1 + x)` and `L₋ = log(1 - x)` (`combQA_art_logNeg`) one has
`exp L₊ = 1 + x`, `exp L₋ = 1 - x` and `log(1 - x²) = L₊ + L₋` (`combQA_art_log_one_sub_sq`, by
taking the logarithm of `exp(L₊ + L₋) = 1 - x²`), so that `(1 - x²)^{1/2} = exp(½ L₊ + ½ L₋)`
and `artanh x = ½ L₊ - ½ L₋`. Since `exp` turns sums into products
(`combQA_art_exp_subst_add`), `(1 - x²)^{1/2} exp(± artanh x) = 1 ± x`, hence
`(1 - x²)^{1/2} cosh(artanh x) = 1` and `(1 - x²)^{1/2} sinh(artanh x) = x`
(`combQA_art_sqrtS_mul_cosh`, `combQA_art_sqrtS_mul_sinh`). The matrix identity then follows
the proof of `combQA_transfer_eq_c`: modulo every degree,
`I + w_b X_b ≡ (1 - w_b²)^{1/2} exp(artanh(w_b) X_b)` (`combQA_art_map_one_add_X`), and the
exponentials of the commuting nilpotent matrices `artanh(w_b) X_b` multiply
(`combQA_art_map_kernel`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The exponential of a sum -/

/-- The exponential series over `ℚ(q)` is exponential: `exp (X₀ + X₁) = exp X₀ * exp X₁`. -/
theorem combQA_art_isExponential_exp :
    PowerSeries.IsExponential (PowerSeries.exp (RatFunc ℚ)) := by
  rw [PowerSeries.isExponential_iff]
  refine ⟨fun p q ↦ ?_, PowerSeries.constantCoeff_exp⟩
  have h : ((p + q).choose p : RatFunc ℚ) * p.factorial * q.factorial = (p + q).factorial := by
    rw [Nat.choose_symm_add]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial p q
  have hp : (p.factorial : RatFunc ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have hq : (q.factorial : RatFunc ℚ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hne : ((p + q).choose p : RatFunc ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_right p q)).ne'
  simp only [PowerSeries.coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rw [← h]
  field_simp

/-- `exp (a + b) = exp a * exp b` for power series over `ℚ(q)` with zero constant term. -/
theorem combQA_art_exp_subst_add {σ : Type*} {a b : MvPowerSeries σ (RatFunc ℚ)}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    (PowerSeries.exp (RatFunc ℚ)).subst (a + b) =
      (PowerSeries.exp (RatFunc ℚ)).subst a * (PowerSeries.exp (RatFunc ℚ)).subst b := by
  have hab : MvPowerSeries.HasSubst ![a, b] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
  have h := congrArg (MvPowerSeries.subst ![a, b])
    combQA_art_isExponential_exp.subst_add_eq_mul
  rw [MvPowerSeries.subst_mul hab] at h
  simp only [PowerSeries.subst] at h
  rw [MvPowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.of_constantCoeff_zero (by simp)).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 0).const hab,
    MvPowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X 1).const hab] at h
  simpa [PowerSeries.subst, MvPowerSeries.subst_add hab, MvPowerSeries.subst_X hab] using h

/-! ### The logarithms `log(1 ± x)` -/

/-- `artanh x = ½ (log(1 + x) - log(1 - x))` as formal power series. -/
theorem combQA_artanhS_eq_log :
    combQA_artanhS = (2 : RatFunc ℚ)⁻¹ • (PowerSeries.log (RatFunc ℚ) -
      PowerSeries.rescale (-1 : RatFunc ℚ) (PowerSeries.log (RatFunc ℚ))) := by
  ext n
  rw [combQA_artanhS, PowerSeries.coeff_mk, PowerSeries.coeff_smul, map_sub,
    PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  rcases Nat.even_or_odd n with h | h
  · have hn : ¬ Odd n := Nat.not_odd_iff_even.mpr h
    simp [h, hn]
  · have hn : ¬ Even n := Nat.not_even_iff_odd.mpr h
    have hn0 : n ≠ 0 := fun h0 ↦ hn (h0 ▸ Even.zero)
    have h1 : Even (n + 1) := h.add_one
    simp [h, hn0, h1.neg_one_pow, h.neg_one_pow]
    ring

/-- `log(1 - x)`, the series `log(1 + x)` at `-x`. -/
noncomputable def combQA_art_logNeg : PowerSeries (RatFunc ℚ) :=
  PowerSeries.rescale (-1 : RatFunc ℚ) (PowerSeries.log (RatFunc ℚ))

/-- `log(1 - x)` has no constant term. -/
theorem combQA_art_constantCoeff_logNeg : PowerSeries.constantCoeff combQA_art_logNeg = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_art_logNeg,
    PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  simp

/-- `exp(log(1 - x)) = 1 - x`. -/
theorem combQA_art_exp_logNeg :
    ((PowerSeries.exp (RatFunc ℚ)).subst combQA_art_logNeg : PowerSeries (RatFunc ℚ)) =
      1 - PowerSeries.X := by
  have h1 : PowerSeries.rescale (-1 : RatFunc ℚ)
      ((PowerSeries.exp (RatFunc ℚ)).subst (PowerSeries.log (RatFunc ℚ))) =
      (PowerSeries.exp (RatFunc ℚ)).subst combQA_art_logNeg := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
      PowerSeries.HasSubst.log (PowerSeries.HasSubst.smul_X' (-1 : RatFunc ℚ)),
      ← PowerSeries.rescale_eq_subst, combQA_art_logNeg]
  rw [← h1, PowerSeries.subst_exp_log]
  simp [PowerSeries.rescale_X]
  ring

/-- `log(exp u) = u` for a series `u` without constant term. -/
theorem combQA_art_log_exp {u : PowerSeries (RatFunc ℚ)}
    (hu : PowerSeries.constantCoeff u = 0) :
    ((PowerSeries.log (RatFunc ℚ)).subst ((PowerSeries.exp (RatFunc ℚ)).subst u - 1) :
      PowerSeries (RatFunc ℚ)) = u := by
  have hs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst u = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_one]
  have h2 : (PowerSeries.exp (RatFunc ℚ) - 1).subst u =
      (PowerSeries.exp (RatFunc ℚ)).subst u - 1 := by
    rw [PowerSeries.subst_sub hs, h1]
  rw [← h2, ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.exp_sub_one hs,
    PowerSeries.subst_log_exp_sub_one, PowerSeries.subst_X hs]

/-- `log(1 - x²) = log(1 + x) + log(1 - x)`. -/
theorem combQA_art_log_one_sub_sq :
    ((PowerSeries.log (RatFunc ℚ)).subst (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2) :
      PowerSeries (RatFunc ℚ)) = PowerSeries.log (RatFunc ℚ) + combQA_art_logNeg := by
  have hX : PowerSeries.constantCoeff (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2) = 0 := by
    simp
  have hs : PowerSeries.HasSubst (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hX
  have h0 : PowerSeries.constantCoeff ((PowerSeries.log (RatFunc ℚ)).subst
      (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2) : PowerSeries (RatFunc ℚ)) = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero hX _ PowerSeries.constantCoeff_log
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst
      (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2) = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_one]
  have e1 : ((PowerSeries.exp (RatFunc ℚ)).subst ((PowerSeries.log (RatFunc ℚ)).subst
      (-(PowerSeries.X : PowerSeries (RatFunc ℚ)) ^ 2)) : PowerSeries (RatFunc ℚ)) =
      1 - PowerSeries.X ^ 2 := by
    rw [← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log hs,
      PowerSeries.subst_exp_log, PowerSeries.subst_add hs, h1, PowerSeries.subst_X hs]
    ring
  have e2 : ((PowerSeries.exp (RatFunc ℚ)).subst
      (PowerSeries.log (RatFunc ℚ) + combQA_art_logNeg) : PowerSeries (RatFunc ℚ)) =
      1 - PowerSeries.X ^ 2 := by
    rw [combQA_art_exp_subst_add PowerSeries.constantCoeff_log
      combQA_art_constantCoeff_logNeg, PowerSeries.subst_exp_log, combQA_art_exp_logNeg]
    ring
  have h3 : PowerSeries.constantCoeff
      (PowerSeries.log (RatFunc ℚ) + combQA_art_logNeg) = 0 := by
    rw [map_add, PowerSeries.constantCoeff_log, combQA_art_constantCoeff_logNeg, add_zero]
  rw [← combQA_art_log_exp h0, e1, ← e2, combQA_art_log_exp h3]

/-! ### The square root `(1 - x²)^{1/2}` -/

/-- `½ u + ½ u = u`. -/
theorem combQA_art_half_add_half (u : PowerSeries (RatFunc ℚ)) :
    (2 : RatFunc ℚ)⁻¹ • u + (2 : RatFunc ℚ)⁻¹ • u = u := by
  rw [← add_smul, ← two_mul, mul_inv_cancel₀ two_ne_zero, one_smul]

/-- `(1 - x²)^{1/2} = exp(½ log(1 + x) + ½ log(1 - x))`. -/
theorem combQA_art_sqrtS_eq :
    combQA_sqrtS = (PowerSeries.exp (RatFunc ℚ)).subst
      ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
        (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) := by
  rw [combQA_sqrtS, combQA_art_log_one_sub_sq, smul_add]

/-- `artanh x = ½ log(1 + x) - ½ log(1 - x)`. -/
theorem combQA_art_artanhS_eq :
    combQA_artanhS = (2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) -
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg := by
  rw [combQA_artanhS_eq_log, smul_sub, combQA_art_logNeg]

/-- `½ log(1 + x)` has no constant term. -/
theorem combQA_art_constantCoeff_half_log :
    PowerSeries.constantCoeff ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ)) = 0 := by
  simp

/-- `½ log(1 - x)` has no constant term. -/
theorem combQA_art_constantCoeff_half_logNeg :
    PowerSeries.constantCoeff ((2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) = 0 := by
  simp [combQA_art_constantCoeff_logNeg]

/-- `artanh` has no constant term. -/
theorem combQA_art_constantCoeff_artanhS : PowerSeries.constantCoeff combQA_artanhS = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_artanhS, PowerSeries.coeff_mk]
  simp

/-- `(1 - x²)^{1/2} · exp(artanh x) = 1 + x`. -/
theorem combQA_art_sqrtS_mul_exp :
    combQA_sqrtS * (PowerSeries.exp (RatFunc ℚ)).subst combQA_artanhS = 1 + PowerSeries.X := by
  have h0 : PowerSeries.constantCoeff ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) = 0 := by
    rw [map_add, combQA_art_constantCoeff_half_log, combQA_art_constantCoeff_half_logNeg,
      add_zero]
  have e : (2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg + combQA_artanhS = PowerSeries.log (RatFunc ℚ) := by
    rw [combQA_art_artanhS_eq, add_add_sub_cancel, combQA_art_half_add_half]
  rw [combQA_art_sqrtS_eq, ← combQA_art_exp_subst_add h0 combQA_art_constantCoeff_artanhS, e,
    PowerSeries.subst_exp_log]

/-- `(1 - x²)^{1/2} · exp(-artanh x) = 1 - x`. -/
theorem combQA_art_sqrtS_mul_exp_neg :
    combQA_sqrtS * (PowerSeries.exp (RatFunc ℚ)).subst (-combQA_artanhS) =
      1 - PowerSeries.X := by
  have h0 : PowerSeries.constantCoeff ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) = 0 := by
    rw [map_add, combQA_art_constantCoeff_half_log, combQA_art_constantCoeff_half_logNeg,
      add_zero]
  have h1 : PowerSeries.constantCoeff (-combQA_artanhS) = 0 := by
    rw [map_neg, combQA_art_constantCoeff_artanhS, neg_zero]
  have e : (2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg + -combQA_artanhS = combQA_art_logNeg := by
    have hpq : ∀ p q : PowerSeries (RatFunc ℚ), p + q + -(p - q) = q + q := fun p q ↦ by abel
    rw [combQA_art_artanhS_eq, hpq, combQA_art_half_add_half]
  rw [combQA_art_sqrtS_eq, ← combQA_art_exp_subst_add h0 h1, e, combQA_art_exp_logNeg]

/-- `((1 - x²)^{1/2})² = 1 - x²`, and the constant coefficient of `(1 - x²)^{1/2}` is `1`. -/
theorem combQA_sqrtS_sq :
    combQA_sqrtS ^ 2 = 1 - PowerSeries.X ^ 2 ∧ PowerSeries.constantCoeff combQA_sqrtS = 1 := by
  have h0 : PowerSeries.constantCoeff ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) = 0 := by
    rw [map_add, combQA_art_constantCoeff_half_log, combQA_art_constantCoeff_half_logNeg,
      add_zero]
  have e : (2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg + ((2 : RatFunc ℚ)⁻¹ • PowerSeries.log (RatFunc ℚ) +
      (2 : RatFunc ℚ)⁻¹ • combQA_art_logNeg) =
      PowerSeries.log (RatFunc ℚ) + combQA_art_logNeg := by
    rw [add_add_add_comm, combQA_art_half_add_half, combQA_art_half_add_half]
  constructor
  · rw [pow_two, combQA_art_sqrtS_eq, ← combQA_art_exp_subst_add h0 h0, e,
      combQA_art_exp_subst_add PowerSeries.constantCoeff_log combQA_art_constantCoeff_logNeg,
      PowerSeries.subst_exp_log, combQA_art_exp_logNeg]
    ring
  · rw [combQA_art_sqrtS_eq]
    exact (PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0 _).trans
      (by rw [PowerSeries.constantCoeff_exp, map_one])

/-- `((1 - w_b²)^{1/2})² = 1 - w_b²` for the bond variable `w_b`, with constant coefficient
`1`. -/
theorem combQA_sqrt_sq (b : Bond) :
    combQA_sqrt b ^ 2 = 1 - (MvPowerSeries.X b : BondSeries) ^ 2 ∧
      MvPowerSeries.constantCoeff (combQA_sqrt b) = 1 := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  constructor
  · rw [combQA_sqrt, ← PowerSeries.subst_pow ha, combQA_sqrtS_sq.1, PowerSeries.subst_sub ha,
      h1, PowerSeries.subst_pow ha, PowerSeries.subst_X ha]
  · rw [combQA_sqrt, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
      (MvPowerSeries.constantCoeff_X b), combQA_sqrtS_sq.2, map_one]

/-! ### The hyperbolic functions at `artanh x` -/

/-- `cosh(artanh x) + sinh(artanh x) = exp(artanh x)`. -/
theorem combQA_art_cosh_add_sinh_artanh :
    combQA_coshS.subst combQA_artanhS + combQA_sinhS.subst combQA_artanhS =
      (PowerSeries.exp (RatFunc ℚ)).subst combQA_artanhS := by
  rw [← PowerSeries.subst_add
    (PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS),
    combQA_cosh_add_sinh]

/-- `cosh(artanh x) - sinh(artanh x) = exp(-artanh x)`. -/
theorem combQA_art_cosh_sub_sinh_artanh :
    combQA_coshS.subst combQA_artanhS - combQA_sinhS.subst combQA_artanhS =
      (PowerSeries.exp (RatFunc ℚ)).subst (-combQA_artanhS) := by
  have hs : PowerSeries.HasSubst combQA_artanhS :=
    PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS
  rw [← PowerSeries.subst_sub hs, combQA_cosh_sub_sinh, PowerSeries.evalNegHom,
    PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply
      (PowerSeries.HasSubst.smul_X' (-1 : RatFunc ℚ)) hs, PowerSeries.subst_smul hs,
    PowerSeries.subst_X hs, neg_one_smul]

/-- The constant `½` times `2` is `1` in the ring of power series. -/
theorem combQA_art_C_half_mul_two :
    PowerSeries.C ((2 : RatFunc ℚ)⁻¹) * (2 : PowerSeries (RatFunc ℚ)) = 1 := by
  rw [← map_ofNat (PowerSeries.C (R := RatFunc ℚ)) 2, ← map_mul,
    inv_mul_cancel₀ two_ne_zero, map_one]

/-- `(1 - x²)^{1/2} · cosh(artanh x) = 1`. -/
theorem combQA_art_sqrtS_mul_cosh :
    combQA_sqrtS * combQA_coshS.subst combQA_artanhS = 1 := by
  have hp := combQA_art_sqrtS_mul_exp
  have hm := combQA_art_sqrtS_mul_exp_neg
  rw [← combQA_art_cosh_add_sinh_artanh] at hp
  rw [← combQA_art_cosh_sub_sinh_artanh] at hm
  obtain ⟨c, hc⟩ : ∃ c : PowerSeries (RatFunc ℚ), c = combQA_coshS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : PowerSeries (RatFunc ℚ), s = combQA_sinhS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  rw [← hc, ← hs] at hp hm
  rw [← hc]
  linear_combination PowerSeries.C ((2 : RatFunc ℚ)⁻¹) * (hp + hm) -
    (combQA_sqrtS * c - 1) * combQA_art_C_half_mul_two

/-- `(1 - x²)^{1/2} · sinh(artanh x) = x`. -/
theorem combQA_art_sqrtS_mul_sinh :
    combQA_sqrtS * combQA_sinhS.subst combQA_artanhS = PowerSeries.X := by
  have hp := combQA_art_sqrtS_mul_exp
  have hm := combQA_art_sqrtS_mul_exp_neg
  rw [← combQA_art_cosh_add_sinh_artanh] at hp
  rw [← combQA_art_cosh_sub_sinh_artanh] at hm
  obtain ⟨c, hc⟩ : ∃ c : PowerSeries (RatFunc ℚ), c = combQA_coshS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : PowerSeries (RatFunc ℚ), s = combQA_sinhS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  rw [← hc, ← hs] at hp hm
  rw [← hs]
  linear_combination PowerSeries.C ((2 : RatFunc ℚ)⁻¹) * (hp - hm) -
    (combQA_sqrtS * s - PowerSeries.X) * combQA_art_C_half_mul_two

/-- `sech(artanh x) = (1 - x²)^{1/2}`: the scalar `C_G` is the same in both sets of
variables. -/
theorem combQA_sech_artanh :
    (combQA_sechS.subst combQA_artanhS : PowerSeries (RatFunc ℚ)) = combQA_sqrtS := by
  have hs : PowerSeries.HasSubst combQA_artanhS :=
    PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst combQA_artanhS = 1 := by
    rw [← PowerSeries.coe_substAlgHom hs, map_one]
  have hc : combQA_sechS.subst combQA_artanhS * combQA_coshS.subst combQA_artanhS = 1 := by
    rw [← PowerSeries.subst_mul hs, mul_comm, combQA_cosh_mul_sech, h1]
  have hsc := combQA_art_sqrtS_mul_cosh
  obtain ⟨c, hcc⟩ : ∃ c : PowerSeries (RatFunc ℚ), c = combQA_coshS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : PowerSeries (RatFunc ℚ), e = combQA_sechS.subst combQA_artanhS :=
    ⟨_, rfl⟩
  rw [← hcc, ← he] at hc
  rw [← hcc] at hsc
  rw [← he]
  linear_combination (-e) * hsc + combQA_sqrtS * hc

/-- `tanh(artanh x) = x`: the variables are related by `w = tanh c` when `c = artanh w`. -/
theorem combQA_tanh_artanh :
    (combQA_tanhS.subst combQA_artanhS : PowerSeries (RatFunc ℚ)) = PowerSeries.X := by
  have hs : PowerSeries.HasSubst combQA_artanhS :=
    PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS
  rw [combQA_tanhS, PowerSeries.subst_mul hs]
  exact (congrArg (combQA_sinhS.subst combQA_artanhS * ·) combQA_sech_artanh).trans
    ((mul_comm _ _).trans combQA_art_sqrtS_mul_sinh)

/-- `tanh x = x + O(x³)`: no constant term, and the coefficient of `x` is `1`. -/
theorem combQA_art_coeff_tanhS :
    PowerSeries.constantCoeff combQA_tanhS = 0 ∧ PowerSeries.coeff 1 combQA_tanhS = 1 := by
  have hs0 : PowerSeries.coeff 0 combQA_sinhS = 0 := by
    rw [combQA_sinhS, PowerSeries.coeff_mk]
    simp
  have hs1 : PowerSeries.coeff 1 combQA_sinhS = 1 := by
    rw [combQA_sinhS, PowerSeries.coeff_mk]
    simp
  have hc0 : PowerSeries.coeff 0 combQA_sechS = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, combQA_sechS,
      PowerSeries.constantCoeff_inv, combQA_constantCoeff_coshS, inv_one]
  constructor
  · rw [combQA_tanhS, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hs0, zero_mul]
  · rw [combQA_tanhS, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [hs0, hs1, hc0]

/-- `artanh(tanh x) = x`. -/
theorem combQA_artanh_tanh :
    (combQA_artanhS.subst combQA_tanhS : PowerSeries (RatFunc ℚ)) = PowerSeries.X :=
  PowerSeries.subst_eq_X_of_subst_eq_X combQA_tanhS combQA_art_coeff_tanhS.1
    (by rw [combQA_art_coeff_tanhS.2]; exact isUnit_one)
    (PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS)
    combQA_tanh_artanh

/-! ### The bond variables -/

/-- `artanh w_b` has no constant term. -/
theorem combQA_art_constantCoeff_artanh (b : Bond) :
    MvPowerSeries.constantCoeff (combQA_artanh b) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X b) _
    combQA_art_constantCoeff_artanhS

/-- The exponent `W₀ = Σ_b artanh(w_b) X_b` has no constant term. -/
theorem combQA_W0w_constantCoeff (Ω : Finset Site) (𝔅 : Finset Bond) (S' S : combA_State Ω) :
    MvPowerSeries.constantCoeff (combQA_W0w Ω 𝔅 S' S) = 0 := by
  rw [combQA_W0w, Matrix.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, combQA_art_constantCoeff_artanh, zero_mul]

/-- A one-variable series evaluated at `artanh x` and then at the bond variable `w_b` is the
series evaluated at `artanh w_b`. -/
theorem combQA_art_subst_artanh (f : PowerSeries (RatFunc ℚ)) (b : Bond) :
    PowerSeries.subst (MvPowerSeries.X b : BondSeries) (PowerSeries.subst combQA_artanhS f) =
      f.subst (combQA_artanh b) :=
  PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' combQA_art_constantCoeff_artanhS)
    (PowerSeries.HasSubst.X b) f

/-- `(1 - w_b²)^{1/2} · cosh(artanh w_b) = 1`. -/
theorem combQA_art_sqrt_mul_cosh (b : Bond) :
    combQA_sqrt b * combQA_coshS.subst (combQA_artanh b) = 1 := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  have h1 : (1 : PowerSeries (RatFunc ℚ)).subst (MvPowerSeries.X b : BondSeries) = 1 := by
    rw [← PowerSeries.coe_substAlgHom ha, map_one]
  rw [combQA_sqrt, ← combQA_art_subst_artanh, ← PowerSeries.subst_mul ha]
  exact (congrArg (PowerSeries.subst (MvPowerSeries.X b : BondSeries))
    combQA_art_sqrtS_mul_cosh).trans h1

/-- `(1 - w_b²)^{1/2} · sinh(artanh w_b) = w_b`. -/
theorem combQA_art_sqrt_mul_sinh (b : Bond) :
    combQA_sqrt b * combQA_sinhS.subst (combQA_artanh b) = MvPowerSeries.X b := by
  have ha : PowerSeries.HasSubst (MvPowerSeries.X b : BondSeries) := PowerSeries.HasSubst.X b
  rw [combQA_sqrt, ← combQA_art_subst_artanh, ← PowerSeries.subst_mul ha]
  exact (congrArg (PowerSeries.subst (MvPowerSeries.X b : BondSeries))
    combQA_art_sqrtS_mul_sinh).trans (PowerSeries.subst_X ha)

/-! ### One bond modulo degree -/

/-- Modulo degree `> d`, a one-variable series evaluated at a series `a` without constant term
is its truncation at degree `d`. -/
theorem combQA_art_degMk_subst (d : ℕ) (f : PowerSeries (RatFunc ℚ)) {a : BondSeries}
    (ha : MvPowerSeries.constantCoeff a = 0) :
    combAN_degMk d (f.subst a) = combAN_degMk d (∑ k ∈ Finset.range (d + 1),
      MvPowerSeries.C (PowerSeries.coeff k f) * a ^ k) := by
  refine combAN_degMk_eq_iff.mpr fun μ hμ ↦ ?_
  rw [PowerSeries.coeff_subst (PowerSeries.HasSubst.of_constantCoeff_zero ha), map_sum,
    finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [MvPowerSeries.coeff_C_mul, smul_eq_mul]
  · intro k hk
    rw [Function.mem_support] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    apply hk
    rw [MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1)
      (by rw [pow_one, ha]) (by omega), smul_zero]

/-- The truncated exponential of `a X_b` is `cosh(a) + sinh(a) X_b`, with `cosh` and `sinh`
truncated at the same degree (since `X_b² = 1`), for every series `a`. -/
theorem combQA_art_expTrunc_flip {Ω : Finset Site} {b : Bond} (hb : b ∈ bonds Ω)
    (a : BondSeries) (d : ℕ) :
    combA_expTrunc (a • combA_flip Ω b) d =
      (∑ k ∈ Finset.range (d + 1), MvPowerSeries.C (PowerSeries.coeff k combQA_coshS) *
        a ^ k) • (1 : combA_Mat Ω) +
      (∑ k ∈ Finset.range (d + 1), MvPowerSeries.C (PowerSeries.coeff k combQA_sinhS) *
        a ^ k) • combA_flip Ω b := by
  rw [combA_expTrunc, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_pow, combQA_flip_pow hb, combQA_coshS, combQA_sinhS, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk]
  rcases Nat.even_or_odd k with h | h
  · have hn : ¬ Odd k := Nat.not_odd_iff_even.mpr h
    simp only [h, hn, ↓reduceIte, map_zero, zero_mul, zero_smul, add_zero, smul_smul]
  · have hn : ¬ Even k := Nat.not_even_iff_odd.mpr h
    simp only [h, hn, ↓reduceIte, map_zero, zero_mul, zero_smul, zero_add, smul_smul]

/-- The matrix `artanh(w_b) X_b` has no constant term. -/
theorem combQA_art_ord_artanh_smul_flip (Ω : Finset Site) (b : Bond) :
    combAN_Ord 1 (combQA_artanh b • combA_flip Ω b) := by
  refine combAN_ord_one_of_noConst fun S' S ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, combQA_art_constantCoeff_artanh, zero_mul]

/-- One factor of the transfer matrix modulo degree `> d`:
`I + w_b X_b ≡ (1 - w_b²)^{1/2} exp(artanh(w_b) X_b)`. -/
theorem combQA_art_map_one_add_X {Ω : Finset Site} {b : Bond} (hb : b ∈ bonds Ω) (d : ℕ) :
    ((1 : combA_Mat Ω) + (MvPowerSeries.X b : BondSeries) • combA_flip Ω b).map
        (combAN_degMk d) =
      (combQA_sqrt b • combA_expTrunc (combQA_artanh b • combA_flip Ω b) d).map
        (combAN_degMk d) := by
  have hE : (1 : combA_Mat Ω) + (MvPowerSeries.X b : BondSeries) • combA_flip Ω b =
      combQA_sqrt b • (combQA_coshS.subst (combQA_artanh b) • (1 : combA_Mat Ω) +
        combQA_sinhS.subst (combQA_artanh b) • combA_flip Ω b) := by
    rw [smul_add, smul_smul, smul_smul, combQA_art_sqrt_mul_cosh, combQA_art_sqrt_mul_sinh,
      one_smul]
  rw [hE, combQA_art_expTrunc_flip hb]
  refine combQA_map_smul_congr d _ ?_
  ext S' S
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add,
    map_mul, combQA_art_degMk_subst d _ (combQA_art_constantCoeff_artanh b)]

/-! ### The identity `T = C_G D exp W₀` in the variables `w` -/

/-- Modulo degree `> d`,
`∏_b (I + w_b X_b) ≡ (∏_b (1 - w_b²)^{1/2}) exp(Σ_b artanh(w_b) X_b)`. -/
theorem combQA_art_map_kernel {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω)
    (d : ℕ) :
    (combQA_kernel (fun b ↦ (MvPowerSeries.X b : BondSeries)) Ω 𝔅).map (combAN_degMk d) =
      (combQA_CGw 𝔅 • combA_expTrunc (combQA_W0w Ω 𝔅) d).map (combAN_degMk d) := by
  classical
  induction 𝔅 using Finset.induction_on with
  | empty =>
    have h0 : combQA_W0w Ω ∅ = 0 := Finset.sum_empty
    have hC : combQA_CGw ∅ = 1 := Finset.prod_empty
    rw [combQA_kernel_empty, hC, one_smul, h0, combAN_map_expTrunc le_rfl (combAN_ord_zero 1),
      Matrix.map_zero _ (map_zero _), IsNilpotent.exp_zero,
      Matrix.map_one _ (map_zero _) (map_one _)]
  | insert b 𝔅 hb ih =>
    have hbΩ : b ∈ bonds Ω := h𝔅 (Finset.mem_insert_self b 𝔅)
    have h𝔅s : 𝔅 ⊆ bonds Ω := (Finset.subset_insert b 𝔅).trans h𝔅
    have hW : combQA_W0w Ω (insert b 𝔅) =
        combQA_artanh b • combA_flip Ω b + combQA_W0w Ω 𝔅 :=
      Finset.sum_insert hb
    have hCG : combQA_CGw (insert b 𝔅) = combQA_sqrt b * combQA_CGw 𝔅 :=
      Finset.prod_insert hb
    have hc : Commute (combQA_artanh b • combA_flip Ω b) (combQA_W0w Ω 𝔅) :=
      Commute.sum_right _ _ _ fun c hc ↦
        ((combQA_flip_commute hbΩ (h𝔅s hc)).smul_right _).smul_left _
    have hcm : Commute ((combQA_artanh b • combA_flip Ω b).map
        (combAN_degMk d)) ((combQA_W0w Ω 𝔅).map (combAN_degMk d)) := by
      show _ * _ = _ * _
      rw [← Matrix.map_mul, ← Matrix.map_mul, hc.eq]
    have h1 := combQA_art_ord_artanh_smul_flip Ω b
    have h2 : combAN_Ord 1 (combQA_W0w Ω 𝔅) :=
      combAN_ord_one_of_noConst (combQA_W0w_constantCoeff Ω 𝔅)
    have hexp : (combA_expTrunc (combQA_artanh b • combA_flip Ω b) d *
        combA_expTrunc (combQA_W0w Ω 𝔅) d).map (combAN_degMk d) =
        (combA_expTrunc (combQA_W0w Ω (insert b 𝔅)) d).map (combAN_degMk d) := by
      rw [Matrix.map_mul, combAN_map_expTrunc le_rfl h1, combAN_map_expTrunc le_rfl h2,
        combAN_map_expTrunc le_rfl (hW ▸ combAN_ord_add h1 h2), hW,
        Matrix.map_add _ (map_add _), IsNilpotent.exp_add_of_commute hcm
          (combAN_isNilpotent_map h1) (combAN_isNilpotent_map h2)]
    rw [← combQA_kernel_insert _ hbΩ hb, Matrix.map_mul, ih h𝔅s,
      combQA_art_map_one_add_X hbΩ d, ← Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hCG]
    exact combQA_map_smul_congr d _ hexp

/-- **NF0** (l.565-575), as written, for the kernel:
`∏_b (I + w_b X_b) = ∏_b (1 - w_b²)^{1/2} · exp(Σ_b artanh(w_b) X_b)`, an exact identity of
matrices of power series in the variables `w` (the left side is `combAN_Pi`, the product in
expanded form, `combQA_kernel_eq_prod`, `combQA_kernel_X`). -/
theorem combQA_kernel_eq_w {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) :
    combAN_Pi Ω 𝔅 = combQA_CGw 𝔅 • combQA_exp (combQA_W0w Ω 𝔅) := by
  rw [← combQA_kernel_X]
  refine Matrix.ext fun S' S ↦ MvPowerSeries.ext fun μ ↦ ?_
  have h1 := (combQA_art_map_kernel h𝔅 μ.degree).trans
    (combQA_map_smul_congr μ.degree (combQA_CGw 𝔅) (combAN_eqModDeg_iff.mp
      (combQA_exp_eqModDeg (combQA_W0w_constantCoeff Ω 𝔅) μ.degree)).symm)
  exact combAN_eqModDeg_iff.mpr h1 S' S μ le_rfl

/-- **NF0** (l.565-575), as written: `T = C_G D exp W₀` with `c_b = artanh w_b`,
`C_G(w) = ∏_b (1 - w_b²)^{1/2}` and `W₀ = Σ_b c_b X_b`, for the transfer matrix
`T = D ∏_b (I + w_b X_b)` in the variables `w`. -/
theorem combQA_transfer_eq_w {Ω : Finset Site} {𝔅 : Finset Bond} (h𝔅 : 𝔅 ⊆ bonds Ω) :
    combQA_Tw Ω 𝔅 = combQA_CGw 𝔅 • (combA_diagD Ω * combQA_exp (combQA_W0w Ω 𝔅)) := by
  rw [combQA_Tw, combQA_kernel_eq_w h𝔅, Matrix.mul_smul]

end Ising3D
