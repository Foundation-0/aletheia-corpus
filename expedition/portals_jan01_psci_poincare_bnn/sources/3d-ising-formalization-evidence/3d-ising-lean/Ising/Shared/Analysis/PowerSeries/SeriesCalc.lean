import Ising.Shared.Isotropic.Coupling.KFormalDefs

/-!
# Calculus of convergent complex power series, for series given as `PowerSeries ℂ`

`GeomBounded P R` says `‖Pₙ‖ ≤ C (n+1)^k Rⁿ`; `seriesSum P z = Σ Pₙ zⁿ`. On `‖z‖ R < 1` the map
`P ↦ seriesSum P z` respects sums, products and derivatives, and a series whose sum vanishes on a
real interval `(0, δ)` is zero.
-/

noncomputable section

open scoped Polynomial

namespace Ising3D

/-- The coefficients of `P` are bounded by `C (n+1)^k Rⁿ` for some `C` and `k`. -/
def GeomBounded (P : PowerSeries ℂ) (R : ℝ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), ∀ n : ℕ, ‖PowerSeries.coeff n P‖ ≤ C * ((n : ℝ) + 1) ^ k * R ^ n

/-- The sum `Σ Pₙ zⁿ` of a power series at a point. -/
def seriesSum (P : PowerSeries ℂ) (z : ℂ) : ℂ := ∑' n : ℕ, PowerSeries.coeff n P * z ^ n

/-- Normal form for `GeomBounded`: the constant may be taken nonnegative, and the exponent of
`n + 1` may be raised to any `m ≥ k`. -/
theorem geomBounded_nf {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ m : ℕ, k ≤ m → ∀ n : ℕ,
      ‖PowerSeries.coeff n P‖ ≤ C * ((n : ℝ) + 1) ^ m * R ^ n := by
  obtain ⟨C, k, h⟩ := hP
  refine ⟨max C 0, le_max_right _ _, k, fun m hm n ↦ (h n).trans ?_⟩
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hRn : 0 ≤ R ^ n := pow_nonneg hR n
  have hpow : ((n : ℝ) + 1) ^ k ≤ ((n : ℝ) + 1) ^ m := pow_le_pow_right₀ h1 hm
  have hpos : 0 ≤ ((n : ℝ) + 1) ^ k := by positivity
  apply mul_le_mul_of_nonneg_right _ hRn
  calc C * ((n : ℝ) + 1) ^ k ≤ max C 0 * ((n : ℝ) + 1) ^ k :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
    _ ≤ max C 0 * ((n : ℝ) + 1) ^ m := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)

/-- Constants are geometrically bounded. -/
theorem geomBounded_C (c : ℂ) (R : ℝ) (hR : 0 ≤ R) : GeomBounded (PowerSeries.C c) R := by
  refine ⟨‖c‖, 0, fun n ↦ ?_⟩
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero n), norm_zero]
    positivity

/-- Polynomials are geometrically bounded with any ratio `R ≥ 1`. -/
theorem geomBounded_polynomial (q : ℂ[X]) (R : ℝ) (hR : 1 ≤ R) :
    GeomBounded (q : PowerSeries ℂ) R := by
  refine ⟨∑ i ∈ q.support, ‖q.coeff i‖, 0, fun n ↦ ?_⟩
  rw [Polynomial.coeff_coe, pow_zero, mul_one]
  have hsum : 0 ≤ ∑ i ∈ q.support, ‖q.coeff i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have hle : ‖q.coeff n‖ ≤ ∑ i ∈ q.support, ‖q.coeff i‖ := by
    by_cases hn : n ∈ q.support
    · exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (q.coeff i)) hn
    · rw [Polynomial.notMem_support_iff.mp hn, norm_zero]
      exact hsum
  calc ‖q.coeff n‖ ≤ ∑ i ∈ q.support, ‖q.coeff i‖ := hle
    _ = (∑ i ∈ q.support, ‖q.coeff i‖) * 1 := (mul_one _).symm
    _ ≤ (∑ i ∈ q.support, ‖q.coeff i‖) * R ^ n := mul_le_mul_of_nonneg_left (one_le_pow₀ hR) hsum

/-- Sums of geometrically bounded series are geometrically bounded. -/
theorem geomBounded_add {P Q : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    (hQ : GeomBounded Q R) : GeomBounded (P + Q) R := by
  obtain ⟨C₁, -, k₁, h₁⟩ := geomBounded_nf hR hP
  obtain ⟨C₂, -, k₂, h₂⟩ := geomBounded_nf hR hQ
  refine ⟨C₁ + C₂, max k₁ k₂, fun n ↦ ?_⟩
  rw [map_add]
  have e₁ := h₁ (max k₁ k₂) (le_max_left _ _) n
  have e₂ := h₂ (max k₁ k₂) (le_max_right _ _) n
  calc ‖PowerSeries.coeff n P + PowerSeries.coeff n Q‖
      ≤ ‖PowerSeries.coeff n P‖ + ‖PowerSeries.coeff n Q‖ := norm_add_le _ _
    _ ≤ C₁ * ((n : ℝ) + 1) ^ max k₁ k₂ * R ^ n + C₂ * ((n : ℝ) + 1) ^ max k₁ k₂ * R ^ n :=
        add_le_add e₁ e₂
    _ = (C₁ + C₂) * ((n : ℝ) + 1) ^ max k₁ k₂ * R ^ n := by ring

/-- Scalar multiples of geometrically bounded series are geometrically bounded. -/
theorem geomBounded_smul {P : PowerSeries ℂ} {R : ℝ} (c : ℂ) (hP : GeomBounded P R) :
    GeomBounded (c • P) R := by
  obtain ⟨C, k, h⟩ := hP
  refine ⟨‖c‖ * C, k, fun n ↦ ?_⟩
  rw [map_smul, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖PowerSeries.coeff n P‖ ≤ ‖c‖ * (C * ((n : ℝ) + 1) ^ k * R ^ n) :=
        mul_le_mul_of_nonneg_left (h n) (norm_nonneg c)
    _ = ‖c‖ * C * ((n : ℝ) + 1) ^ k * R ^ n := by ring

/-- Products of geometrically bounded series are geometrically bounded. -/
theorem geomBounded_mul {P Q : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    (hQ : GeomBounded Q R) : GeomBounded (P * Q) R := by
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := geomBounded_nf hR hP
  obtain ⟨C₂, hC₂, k₂, h₂⟩ := geomBounded_nf hR hQ
  refine ⟨C₁ * C₂, k₁ + k₂ + 1, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖PowerSeries.coeff p.1 P * PowerSeries.coeff p.2 Q‖ ≤
        C₁ * C₂ * ((n : ℝ) + 1) ^ (k₁ + k₂) * R ^ n := by
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hi : (p.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (p.1 : ℝ) ≤ n := by exact_mod_cast (hp ▸ Nat.le_add_right p.1 p.2)
      linarith
    have hj : (p.2 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (p.2 : ℝ) ≤ n := by exact_mod_cast (hp ▸ Nat.le_add_left p.2 p.1)
      linarith
    rw [norm_mul]
    calc ‖PowerSeries.coeff p.1 P‖ * ‖PowerSeries.coeff p.2 Q‖
        ≤ (C₁ * ((p.1 : ℝ) + 1) ^ k₁ * R ^ p.1) * (C₂ * ((p.2 : ℝ) + 1) ^ k₂ * R ^ p.2) :=
          mul_le_mul (h₁ k₁ le_rfl p.1) (h₂ k₂ le_rfl p.2) (norm_nonneg _) (by positivity)
      _ ≤ (C₁ * ((n : ℝ) + 1) ^ k₁ * R ^ p.1) * (C₂ * ((n : ℝ) + 1) ^ k₂ * R ^ p.2) := by
          gcongr
      _ = C₁ * C₂ * ((n : ℝ) + 1) ^ (k₁ + k₂) * R ^ n := by
          rw [← hp, pow_add, pow_add]
          ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq ?_)
  rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
  push_cast
  ring

/-- Powers of a geometrically bounded series are geometrically bounded. -/
theorem geomBounded_pow {P : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hP : GeomBounded P R)
    (j : ℕ) : GeomBounded (P ^ j) R := by
  induction j with
  | zero =>
    rw [pow_zero, ← map_one (PowerSeries.C (R := ℂ))]
    exact geomBounded_C 1 R (zero_le_one.trans hR)
  | succ j ih =>
    rw [pow_succ]
    exact geomBounded_mul (zero_le_one.trans hR) ih hP

/-- The derivative of a geometrically bounded series is geometrically bounded. -/
theorem geomBounded_derivative {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hP : GeomBounded P R) : GeomBounded (PowerSeries.derivative P) R := by
  obtain ⟨C, hC, k, h⟩ := geomBounded_nf hR hP
  refine ⟨C * R * 2 ^ k, k + 1, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_derivative, norm_mul]
  have hn : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring, Complex.norm_natCast]
    push_cast
    ring
  rw [hn]
  have h2 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    push_cast
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc ‖PowerSeries.coeff (n + 1) P‖ * ((n : ℝ) + 1)
      ≤ (C * (((n + 1 : ℕ) : ℝ) + 1) ^ k * R ^ (n + 1)) * ((n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_right (h k le_rfl (n + 1)) (by positivity)
    _ ≤ (C * (2 * ((n : ℝ) + 1)) ^ k * R ^ (n + 1)) * ((n : ℝ) + 1) := by
        gcongr
    _ = C * R * 2 ^ k * ((n : ℝ) + 1) ^ (k + 1) * R ^ n := by
        rw [mul_pow, pow_succ, pow_succ]
        ring

/-- `θ = (1 - x²) d/dx` preserves geometric boundedness. -/
theorem geomBounded_thetaOp {P : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hP : GeomBounded P R) :
    GeomBounded (thetaOp P) R := by
  have hpoly : (1 - PowerSeries.X ^ 2 : PowerSeries ℂ) =
      ((1 - Polynomial.X ^ 2 : ℂ[X]) : PowerSeries ℂ) := by
    simp
  rw [thetaOp, hpoly]
  exact geomBounded_mul (zero_le_one.trans hR) (geomBounded_polynomial _ R hR)
    (geomBounded_derivative (zero_le_one.trans hR) hP)

/-- A polynomial expression in a geometrically bounded series is geometrically bounded. -/
theorem geomBounded_aeval {S : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hS : GeomBounded S R)
    (q : ℂ[X]) : GeomBounded (Polynomial.aeval S q) R := by
  rw [Polynomial.aeval_eq_sum_range]
  refine Finset.sum_induction _ (fun T ↦ GeomBounded T R)
    (fun a b ha hb ↦ geomBounded_add (zero_le_one.trans hR) ha hb) ?_
    (fun i _ ↦ geomBounded_smul _ (geomBounded_pow hR hS i))
  exact ⟨0, 0, fun n ↦ by simp⟩

/-- Absolute convergence inside the disc `‖z‖ R < 1`. -/
theorem summable_norm_seriesSum {P : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    {z : ℂ} (hz : ‖z‖ * R < 1) : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n P * z ^ n‖ := by
  obtain ⟨C, hC, k, h⟩ := geomBounded_nf hR hP
  have hr0 : 0 ≤ ‖z‖ * R := by positivity
  have hmaj : Summable fun n : ℕ ↦
      C * 2 ^ k * ((n : ℝ) ^ k * (‖z‖ * R) ^ n + (‖z‖ * R) ^ n) :=
    ((summable_pow_mul_geometric_of_norm_lt_one k
      (by rwa [Real.norm_of_nonneg hr0])).add (summable_geometric_of_lt_one hr0 hz)).mul_left _
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hmaj
  rw [norm_mul, norm_pow]
  have hpow : ((n : ℝ) + 1) ^ k ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero, zero_add, one_pow]
      have : (0 : ℝ) ≤ 0 ^ k := pow_nonneg le_rfl k
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num)]
    · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      calc ((n : ℝ) + 1) ^ k ≤ (2 * (n : ℝ)) ^ k := by gcongr; linarith
        _ = 2 ^ k * (n : ℝ) ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * ((n : ℝ) ^ k + 1) := by gcongr; linarith
  calc ‖PowerSeries.coeff n P‖ * ‖z‖ ^ n ≤ (C * ((n : ℝ) + 1) ^ k * R ^ n) * ‖z‖ ^ n :=
        mul_le_mul_of_nonneg_right (h k le_rfl n) (by positivity)
    _ = C * ((n : ℝ) + 1) ^ k * (‖z‖ * R) ^ n := by rw [mul_pow]; ring
    _ ≤ C * (2 ^ k * ((n : ℝ) ^ k + 1)) * (‖z‖ * R) ^ n := by gcongr
    _ = C * 2 ^ k * ((n : ℝ) ^ k * (‖z‖ * R) ^ n + (‖z‖ * R) ^ n) := by ring

/-- The sum of a constant series. -/
theorem seriesSum_C (c : ℂ) (z : ℂ) : seriesSum (PowerSeries.C c) z = c := by
  unfold seriesSum
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    rw [PowerSeries.coeff_C, ite_eq_right hn, zero_mul]

/-- The sum of a polynomial is its value. -/
theorem seriesSum_polynomial (q : ℂ[X]) (z : ℂ) : seriesSum (q : PowerSeries ℂ) z = q.eval z := by
  unfold seriesSum
  simp_rw [Polynomial.coeff_coe]
  rw [tsum_eq_sum (s := q.support), Polynomial.eval_eq_sum, Polynomial.sum_def]
  intro n hn
  rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

/-- `seriesSum` is additive inside the disc of convergence. -/
theorem seriesSum_add {P Q : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    (hQ : GeomBounded Q R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    seriesSum (P + Q) z = seriesSum P z + seriesSum Q z := by
  unfold seriesSum
  simp_rw [map_add, add_mul]
  exact (summable_norm_seriesSum hR hP hz).of_norm.tsum_add
    (summable_norm_seriesSum hR hQ hz).of_norm

/-- `seriesSum` commutes with scalar multiplication. -/
theorem seriesSum_smul (c : ℂ) (P : PowerSeries ℂ) (z : ℂ) :
    seriesSum (c • P) z = c * seriesSum P z := by
  unfold seriesSum
  simp_rw [map_smul, smul_eq_mul, mul_assoc]
  exact tsum_mul_left

/-- `seriesSum` is multiplicative inside the disc of convergence (Cauchy product). -/
theorem seriesSum_mul {P Q : PowerSeries ℂ} {R : ℝ} (hR : 0 ≤ R) (hP : GeomBounded P R)
    (hQ : GeomBounded Q R) {z : ℂ} (hz : ‖z‖ * R < 1) :
    seriesSum (P * Q) z = seriesSum P z * seriesSum Q z := by
  unfold seriesSum
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (summable_norm_seriesSum hR hP hz)
    (summable_norm_seriesSum hR hQ hz)]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [← hp, pow_add]
  ring

/-- `seriesSum` of a power of `S` is the power of the sum. -/
theorem seriesSum_pow {S : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hS : GeomBounded S R)
    {z : ℂ} (hz : ‖z‖ * R < 1) (j : ℕ) : seriesSum (S ^ j) z = seriesSum S z ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, ← map_one (PowerSeries.C (R := ℂ)), seriesSum_C]
  | succ j ih =>
    rw [pow_succ, pow_succ,
      seriesSum_mul (zero_le_one.trans hR) (geomBounded_pow hR hS j) hS hz, ih]

/-- `seriesSum` of a polynomial expression in `S` is the polynomial evaluated at the sum. -/
theorem seriesSum_aeval {S : PowerSeries ℂ} {R : ℝ} (hR : 1 ≤ R) (hS : GeomBounded S R)
    (q : ℂ[X]) {z : ℂ} (hz : ‖z‖ * R < 1) :
    seriesSum (Polynomial.aeval S q) z = q.eval (seriesSum S z) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add, seriesSum_add (zero_le_one.trans hR)
      (geomBounded_aeval hR hS p) (geomBounded_aeval hR hS q) hz, hp, hq]
  | monomial j a =>
    rw [Polynomial.aeval_monomial, ← Algebra.smul_def, seriesSum_smul,
      seriesSum_pow hR hS hz j, Polynomial.eval_monomial]

end Ising3D
