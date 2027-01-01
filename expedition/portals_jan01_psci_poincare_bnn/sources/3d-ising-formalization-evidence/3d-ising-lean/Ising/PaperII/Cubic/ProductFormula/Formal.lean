import Ising.PaperII.Cubic.ProductFormula.Definitions
import Ising.PaperII.Cubic.Lattices.Order

/-!
# Formal logarithms, exponentials, rational powers and total orders (stage AE)

Generic facts about the formal objects of `CubAEDefs.lean` over `ℚ`, for multivariate series in
any set of variables `σ` (Section 1 and Section 5 of `manuscript/cubic_ising_ams.tex`):

* `log (P Q) = log P + log Q`, `log P^n = n log P`, `log P⁻¹ = -log P`, `log 1 = 0` for series
  with constant term `1`; `exp (U + V) = exp U exp V`, `exp 0 = 1`, `exp (log P) = P`,
  `log (exp U) = U`;
* the formal power `P^r = exp (r log P)`: `P^n` for natural `n` is the ordinary power
  (`cubAE_fpow_natCast`), `log P^r = r log P`, `P^{r + s} = P^r P^s`;
* the total-order calculus of `O_tot` (`cubAB_IsOTot`): sums, differences, scalar multiples,
  products with an arbitrary series, and `exp U - 1 = O_tot(t^r)` when `U = O_tot(t^r)` and
  `U` has constant term `0` (tex 1063-1064).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open PowerSeries

variable {σ : Type*}

/-! ### Logarithm and exponential -/

/-- `log P` has constant term `0` when `P` has constant term `1`. -/
theorem cubAE_constantCoeff_log {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1) :
    MvPowerSeries.constantCoeff (cubAE_log P) = 0 :=
  constantCoeff_subst_eq_zero (by simp [hP]) _ constantCoeff_log

/-- `exp U` has constant term `1` when `U` has constant term `0`. -/
theorem cubAE_constantCoeff_exp {U : MvPowerSeries σ ℚ} (hU : MvPowerSeries.constantCoeff U = 0) :
    MvPowerSeries.constantCoeff (cubAE_exp U) = 1 := by
  rw [cubAE_exp, constantCoeff_subst_of_constantCoeff_zero hU, constantCoeff_exp, map_one]

/-- `log (P Q) = log P + log Q` for series with constant term `1`. -/
theorem cubAE_log_mul {P Q : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1)
    (hQ : MvPowerSeries.constantCoeff Q = 1) :
    cubAE_log (P * Q) = cubAE_log P + cubAE_log Q :=
  cubAA_log_mul hP hQ

/-- `log 1 = 0`. -/
theorem cubAE_log_one : cubAE_log (1 : MvPowerSeries σ ℚ) = 0 := by
  have h := cubAE_log_mul (σ := σ) (P := 1) (Q := 1) (by simp) (by simp)
  rw [mul_one] at h
  exact left_eq_add.1 h

/-- `log P^n = n log P` for a series with constant term `1`. -/
theorem cubAE_log_pow {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1) (n : ℕ) :
    cubAE_log (P ^ n) = (n : ℚ) • cubAE_log P := by
  induction n with
  | zero => simp [cubAE_log_one]
  | succ n ih =>
    rw [pow_succ, cubAE_log_mul (by rw [map_pow, hP, one_pow]) hP, ih, Nat.cast_succ, add_smul,
      one_smul]

/-- `log P⁻¹ = -log P` for a series with constant term `1`. -/
theorem cubAE_log_inv {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1) :
    cubAE_log P⁻¹ = -cubAE_log P := by
  have hi : MvPowerSeries.constantCoeff P⁻¹ = 1 := by
    rw [MvPowerSeries.constantCoeff_inv, hP, inv_one]
  have h := cubAE_log_mul hP hi
  rw [MvPowerSeries.mul_inv_cancel P (by rw [hP]; exact one_ne_zero), cubAE_log_one] at h
  rw [eq_neg_iff_add_eq_zero, add_comm, ← h]

/-- `exp (U + V) = exp U exp V` for series with constant term `0`. -/
theorem cubAE_exp_add {U V : MvPowerSeries σ ℚ} (hU : MvPowerSeries.constantCoeff U = 0)
    (hV : MvPowerSeries.constantCoeff V = 0) :
    cubAE_exp (U + V) = cubAE_exp U * cubAE_exp V :=
  cubAA_exp_add hU hV

/-- `exp 0 = 1`. -/
theorem cubAE_exp_zero : cubAE_exp (0 : MvPowerSeries σ ℚ) = 1 := by
  have h := cubAE_exp_add (σ := σ) (U := 0) (V := 0) (by simp) (by simp)
  rw [add_zero] at h
  have h1 : MvPowerSeries.constantCoeff (cubAE_exp (0 : MvPowerSeries σ ℚ)) ≠ 0 := by
    rw [cubAE_constantCoeff_exp (by simp)]
    exact one_ne_zero
  have h2 := congrArg (· * (cubAE_exp (0 : MvPowerSeries σ ℚ))⁻¹) h
  simp only [mul_assoc, MvPowerSeries.mul_inv_cancel _ h1, mul_one] at h2
  exact h2.symm

/-- `exp (log P) = P` for a series with constant term `1`. -/
theorem cubAE_exp_log {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1) :
    cubAE_exp (cubAE_log P) = P := by
  rw [cubAE_exp, cubAE_log, cubAA_exp_log (by simp [hP]), add_sub_cancel]

/-- `log (exp U) = U` for a series with constant term `0`. -/
theorem cubAE_log_exp {U : MvPowerSeries σ ℚ} (hU : MvPowerSeries.constantCoeff U = 0) :
    cubAE_log (cubAE_exp U) = U :=
  cubAA_log_exp hU

/-! ### Rational powers -/

/-- `P^r = exp (r log P)` has constant term `1`. -/
theorem cubAE_constantCoeff_fpow {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1)
    (r : ℚ) : MvPowerSeries.constantCoeff (cubAE_fpow P r) = 1 :=
  cubAE_constantCoeff_exp (by rw [MvPowerSeries.constantCoeff_smul, cubAE_constantCoeff_log hP,
    smul_zero])

/-- `log P^r = r log P`. -/
theorem cubAE_log_fpow {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1) (r : ℚ) :
    cubAE_log (cubAE_fpow P r) = r • cubAE_log P :=
  cubAE_log_exp (by rw [MvPowerSeries.constantCoeff_smul, cubAE_constantCoeff_log hP, smul_zero])

/-- For a natural exponent the formal power is the ordinary power: `P^{(n : ℚ)} = P^n`. -/
theorem cubAE_fpow_natCast {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1)
    (n : ℕ) : cubAE_fpow P n = P ^ n := by
  rw [cubAE_fpow, ← cubAE_log_pow hP, cubAE_exp_log (by rw [map_pow, hP, one_pow])]

/-- `P^{r + s} = P^r P^s`. -/
theorem cubAE_fpow_add {P : MvPowerSeries σ ℚ} (hP : MvPowerSeries.constantCoeff P = 1)
    (r s : ℚ) : cubAE_fpow P (r + s) = cubAE_fpow P r * cubAE_fpow P s := by
  have h0 : ∀ q : ℚ, MvPowerSeries.constantCoeff (q • cubAE_log P) = 0 := fun q ↦ by
    rw [MvPowerSeries.constantCoeff_smul, cubAE_constantCoeff_log hP, smul_zero]
  rw [cubAE_fpow, add_smul, cubAE_exp_add (h0 r) (h0 s)]
  rfl

/-! ### Total orders -/

/-- `O_tot(t^m)` is preserved under sums. -/
theorem cubAE_isOTot_add {F G : MvPowerSeries σ ℚ} {m : ℕ} (hF : cubAB_IsOTot F m)
    (hG : cubAB_IsOTot G m) : cubAB_IsOTot (F + G) m := by
  rw [cubAB_isOTot_iff] at *
  intro α hα
  rw [map_add, hF α hα, hG α hα, add_zero]

/-- `O_tot(t^m)` is preserved under differences. -/
theorem cubAE_isOTot_sub {F G : MvPowerSeries σ ℚ} {m : ℕ} (hF : cubAB_IsOTot F m)
    (hG : cubAB_IsOTot G m) : cubAB_IsOTot (F - G) m := by
  rw [cubAB_isOTot_iff] at *
  intro α hα
  rw [map_sub, hF α hα, hG α hα, sub_zero]

/-- `O_tot(t^m)` is weaker for smaller `m`. -/
theorem cubAE_isOTot_mono {F : MvPowerSeries σ ℚ} {m n : ℕ} (hF : cubAB_IsOTot F m)
    (hnm : n ≤ m) : cubAB_IsOTot F n := by
  rw [cubAB_isOTot_iff] at *
  exact fun α hα ↦ hF α (lt_of_lt_of_le hα hnm)

/-- `O_tot(t^m)` is an ideal: `G F = O_tot(t^m)` for every `G` when `F = O_tot(t^m)`. -/
theorem cubAE_isOTot_mul_left {F : MvPowerSeries σ ℚ} {m : ℕ} (G : MvPowerSeries σ ℚ)
    (hF : cubAB_IsOTot F m) : cubAB_IsOTot (G * F) m := by
  rw [cubAB_IsOTot, cubAB_ordTot_eq_order] at *
  exact hF.trans (le_add_self.trans MvPowerSeries.le_order_mul)

/-- If `U` has constant term `0` and `U = O_tot(t^r)`, then `exp U - 1 = O_tot(t^r)`
(tex 1063-1064): only the term `U^0 = 1` of `exp U = Σ U^k / k!` has monomials of total
degree `< r`. -/
theorem cubAE_isOTot_exp_sub_one {U : MvPowerSeries σ ℚ} {r : ℕ}
    (hU : MvPowerSeries.constantCoeff U = 0) (hr : cubAB_IsOTot U r) :
    cubAB_IsOTot (cubAE_exp U - 1) r := by
  have hord : (r : ℕ∞) ≤ U.order := by rwa [cubAB_IsOTot, cubAB_ordTot_eq_order] at hr
  rw [cubAB_isOTot_iff]
  intro α hα
  rw [map_sub, cubAE_exp, cubAA_coeff_exp_subst hU, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [pow_succ, MvPowerSeries.coeff_of_lt_order, mul_zero]
    calc (α.degree : ℕ∞) < r := by exact_mod_cast hα
      _ ≤ U.order := hord
      _ ≤ (U ^ j).order + U.order := le_add_self
      _ ≤ (U ^ j * U).order := MvPowerSeries.le_order_mul
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

end

end Ising3D
