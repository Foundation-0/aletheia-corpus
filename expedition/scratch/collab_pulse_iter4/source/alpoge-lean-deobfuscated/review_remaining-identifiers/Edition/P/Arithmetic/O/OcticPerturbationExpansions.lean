/- Reading edition
Expands fourth and eighth powers to control perturbations of an octic equation and derives
divisibility and reduction identities for the normalized parameters.
-/

import P.Arithmetic.O.OcticValueContextsAndReductions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

section
variable {B : Type} [CommRing B]
theorem quartic_auxiliary_expansion (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, ((t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4) *
    ((1 + m * a) ^ 4 - 1) + ((t + m * (a + d)) ^ 4 - t ^ 4) * t ^ 4 - ((1 + m * a) ^ 4 - 1) =
    m ^ 4 * (a * (1 + t) + d * (t + m * a)) ^ 4 + 2 * m ^ 2 * r :=
  ⟨-11*a^2 + m*(-26*a^3 + m*(-35*a^4 + m*(a*(a*(a*(a*(-26*a + 6*d) + 12*d^2) + 8*d^3) + 2*d^4) +
    m*(a^2*(a*(a*(a*(-11*a + 12*d) + 15*d^2) + 12*d^3) + 3*d^4) + m*(a^5*m*(a*(2*a*d + 3*d^2) + 2*d^3) +
    a^3*t*(a^2*(a*(2*a + 6*d) + 6*d^2) - 2*d^4) + a^3*(a*(a*(a*(-2*a + 8*d) + 12*d^2) + 6*d^3) +
    2*d^4)) + t*(a^3*(a*(a*(8*a + 24*d) + 18*d^2) + 2*d^3) + a^2*t*(a*(a^2*(3*a + 6*d) - 6*d^3) - 3*d^4))) +
    t*(a^2*(a*(a*(12*a + 30*d) + 30*d^2) + 12*d^3) + t*(a^2*(a^2*(12*a + 18*d) - 6*d^3) + a*t*(a*(a*(2*a^2 - 6*d^2) - 6*d^3) - 2*d^4)))) +
    t*(a*(a*(a*(6*a + 22*d) + 24*d^2) + 8*d^3) + t*(a^2*(a*(15*a + 30*d) + 15*d^2) + a*t*(a*(a*(6*a +
    2*d) - 6*d^2) - 2*d^3)))) + t^2*(a*(a*(12*a + 24*d) + 12*d^2) + t*(a^2*(12*a + 12*d) + t^2*(a*(a*(2*a +
    6*d) + 6*d^2) + 2*d^3)))) + t^3*(a*(8*a + 8*d) + t^3*(a*(3*a + 6*d) + 3*d^2)) +
    m ^ 3 * u * (a*t^7 - a + d*t^7), by linear_combination 2 * m * (a*t^7 - a + d*t^7) * h⟩
theorem quartic_gap_expansion (m u a d t : B) (h : 2 = m ^ 4 * u) : ∃ r, (t + m * (a + d)) ^ 4 + 1 - t ^ 4 - (1 + m * a) ^ 4 =
    m ^ 4 * d ^ 4 + 2 * m ^ 2 * r :=
  ⟨-3*a^2 + m*(-2*a^3 + a*m*(a*(2*a*d + 3*d^2) + 2*d^3) + t*(a*(a*(2*a + 6*d) + 6*d^2) + 2*d^3)) +
    t^2*(a*(3*a + 6*d) + 3*d^2) +
    m ^ 3 * u * (a*t^3 - a + d*t^3), by linear_combination 2 * m * (a*t^3 - a + d*t^3) * h⟩
theorem one_add_eighth_scaled_expansion (m u a : B) (h : 2 = m ^ 4 * u) : ∃ r, (1 + m * a) ^ 8 - 1 = m ^ 8 * (a ^ 8 + u * a ^ 4 + u ^ 2 * m ^ 2 * r) :=
  ⟨7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a, by
    linear_combination (4 * m * a + m ^ 4 * a ^ 4 + (2 + m ^ 4 * u) * m ^ 2 *
      (7*a^2 + m*(14*a^3 + m*(17*a^4 + m*(14*a^5 + m*(2*a^7*m + 7*a^6)))) + m ^ 3 * u * a)) * h⟩
theorem add_eighth_mod_two_mul_right (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * y * r := ⟨4*x^7 + 14*x^6*y + 28*x^5*y^2 + 35*x^4*y^3 + 28*x^3*y^4 + 14*x^2*y^5 + 4*x*y^6, by ring⟩
theorem add_eighth_mod_four (x y : B) : ∃ r, (x + y) ^ 8 = x ^ 8 + y ^ 8 + 2 * x ^ 4 * y ^ 4 + 4 * r := ⟨2*x^7*y + 7*x^6*y^2 + 14*x^5*y^3 + 17*x^4*y^4 + 14*x^3*y^5 + 7*x^2*y^6 + 2*x*y^7, by ring⟩
end

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "A" => nuUnitBall K t
local notation "T" => tInUnitBall K t

structure NormalForm2 (C : CurveData K t) (μ φ a δ : A) : Prop where
  hNormSpec4 : IsConstant μ
  smulCancels : IsConstant φ
  ga : HasLevel 1 a
  hMem40 : HasLevel 1 δ
  hz : C.z = 1 + μ * a
  hx : C.x = T + μ * (a + φ * δ)
  two : 2 = μ ^ 4 * φ ^ 8

variable {C : CurveData K t} {μ φ a δ : nuUnitBall K t}
theorem CurveData.exists_eighth_power_relation (C : CurveData K t) {u d : A} (h : 2 = μ ^ 4 * u) (hz : C.z = 1 + μ * a) (hx : C.x = T + μ * (a + d)) :
    ∃ r, d ^ 8 = u * (u * μ ^ 2 * r - (a * (1 + T) + d * (T + μ * a)) ^ 4) := by
  obtain ⟨r, hr⟩ := quartic_auxiliary_expansion μ u a d T h
  obtain ⟨r', hr'⟩ := quartic_gap_expansion μ u a d T h
  rw [← hz, ← hx] at hr hr'
  have m0 : μ ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using h)
  refine ⟨-r - μ ^ 4 * d ^ 4 * r' - μ ^ 2 * r' ^ 2, mul_left_cancel₀ (pow_ne_zero 8 m0) ?_⟩
  generalize a * (1 + T) + d * (T + μ * a) = q at hr ⊢
  linear_combination C.eq - 2 * hr - (C.x ^ 4 + 1 - T ^ 4 - C.z ^ 4 + μ ^ 4 * d ^ 4 + 2 * μ ^ 2 * r') * hr' -
    (μ ^ 4 * q ^ 4 + (2 + μ ^ 4 * u) * μ ^ 2 * (r + μ ^ 4 * d ^ 4 * r' + μ ^ 2 * r' ^ 2)) * h
theorem CurveData.exists_normalization [IsAlgClosed K] (C : CurveData K t) (hNormSpec4 : IsConstant μ) (h : unitBallNu (2 : A) ≤ unitBallNu (μ ^ 4)) (hz : unitBallNu (C.z - 1) ≤ unitBallNu μ)
    (hx : unitBallNu (C.x - T) ≤ unitBallNu μ) : ∃ φ a δ, NormalForm2 C μ φ a δ := by
  have xRenaming := C.xRenaming
  have zRenaming := C.zRenaming
  obtain ⟨u, hu, hPowRoot, -⟩ := (hNormSpec4.pow 4).exists_factor_of_le h
  obtain ⟨φ, smulCancels, rfl⟩ := (hPowRoot (IsConstant.ofNat_mem2 2)).root4 (n := 8) (by norm_num)
  obtain ⟨a, ha, -, ga⟩ := hNormSpec4.exists_factor_of_le hz
  obtain ⟨d, hd, -, hdSpec⟩ := hNormSpec4.exists_factor_of_le (size_sub_le2 hx hz)
  have e1 : C.z = 1 + μ * a := by linear_combination ha
  have e2 : C.x = T + μ * (a + d) := by linear_combination ha + hd
  obtain ⟨r, hr⟩ := C.exists_eighth_power_relation hu e1 e2
  obtain ⟨δ, rfl, -, hMem40⟩ := smulCancels.exists_factor_of_le (g := d) (le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (val_nonneg2 _) (by
    rw [← size_pow, ← size_pow, hr]; exact size_mul_le_left _ _))
  exact ⟨φ, a, δ, hNormSpec4, smulCancels, ga 1 (by gg), hMem40 1 (hdSpec 1 (by gg)), e1, e2, hu⟩
namespace NormalForm2
variable (N : NormalForm2 C μ φ a δ)
include N
theorem hMuPos2 : μ ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using N.two)
theorem phi_ne_zero : φ ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using N.two)
theorem fourth_pow_error_factorization : ∃ r, (δ ^ 2 - (a * (1 + T) + φ * δ * (T + μ * a))) ^ 4 = φ ^ 8 * μ ^ 2 * r := by
  obtain ⟨r, hr⟩ := C.exists_eighth_power_relation N.two N.hz N.hx
  generalize a * (1 + T) + φ * δ * (T + μ * a) = q at hr ⊢
  rw [mul_pow] at hr
  have := mul_left_cancel₀ (pow_ne_zero 8 N.phi_ne_zero) hr
  exact ⟨r + μ ^ 2 * (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3), by
    linear_combination this + (-2 * δ ^ 6 * q + 3 * δ ^ 4 * q ^ 2 - 2 * δ ^ 2 * q ^ 3) * N.two⟩
theorem up (n : ℕ) {f g : A} (h : unitBallNu f < unitBallNu g) : unitBallNu (μ ^ n * f) < unitBallNu (μ ^ n * g) := by
  rw [(N.hNormSpec4.pow n).size_mul3, (N.hNormSpec4.pow n).size_mul3]
  exact mul_lt_mul_of_pos_left h (size_pos_of_ne_zero (pow_ne_zero n N.hMuPos2))
theorem exists_reduction_of_quartic_approx (L : List (ℕ × A)) {π s y₀ y₁ : A} (hL : L.Forall fun q => HasLevel q.1 q.2) (hPiCancels : IsConstant π)
    (h1 : unitBallNu (φ ^ 8 * μ ^ 2) < unitBallNu π) (g₀ : HasLevel 3 y₀) (g₁ : HasLevel 3 y₁)
    (h : unitBallNu ((a * (1 + T) + φ * δ * (T + μ * a)) ^ 4 * C.p - π * s - T ^ 7 * y₀ - y₁) < unitBallNu π) :
    ∃ R : ReductionSystem K t, R.SupportsList L ∧ ∃ y y', R.Good 3 y ∧ R.Good 3 y' ∧ ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v := by
  have hNormSpec4 := N.hNormSpec4
  obtain ⟨r, hr⟩ := quartic_auxiliary_expansion μ _ a (φ * δ) T N.two
  rw [← N.hz, ← N.hx] at hr
  have e : 2 * μ ^ 2 = μ ^ 4 * (φ ^ 8 * μ ^ 2) := by linear_combination μ ^ 2 * N.two
  refine C.list_bound L μ (μ ^ 4 * π) s (μ ^ 4 * y₀) (μ ^ 4 * y₁) hL (by cn) ((congrArg unitBallNu N.two).le.trans (size_mul_le_left _ _))
    (by rw [N.hz, add_sub_cancel_left]; exact size_mul_le_left _ _) (by rw [N.hx, add_sub_cancel_left]; exact size_mul_le_left _ _)
    ((congrArg unitBallNu e).trans_lt (N.up 4 h1)) (by gg) (by gg) ?_
  exact (congrArg unitBallNu (by rw [quarticPolynomial, hr, e]; ring)).trans_lt (N.up 4 (size_add_lt h ((size_mul_le_left _ (r * C.p)).trans_lt h1)))
theorem exists_cubic_residues_of_product_approx {π s y y' : A} (hPiCancels : IsConstant π) (h1 : unitBallNu (φ ^ 16 * μ ^ 2) < unitBallNu π) (hy : HasLevel 3 y) (hy' : HasLevel 3 y')
    (h : unitBallNu ((a ^ 8 + φ ^ 8 * a ^ 4) * C.p - π * s - T ^ 7 * y - y') < unitBallNu π) :
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have hNormSpec4 := N.hNormSpec4
  obtain ⟨r, hr⟩ := one_add_eighth_scaled_expansion μ _ a N.two
  rw [← N.hz] at hr
  refine C.exists_cubic_residues_of_product_approx (π := μ ^ 8 * π) (y := μ ^ 8 * y) (y' := μ ^ 8 * y') (by cn) (by gg) (by gg) ?_
  exact (congrArg unitBallNu (by rw [hr]; ring)).trans_lt (N.up 8 (size_add_lt h ((size_mul_le_left _ (r * C.p)).trans_lt h1)))
end NormalForm2

end ArithmeticCore.GaussNorm
