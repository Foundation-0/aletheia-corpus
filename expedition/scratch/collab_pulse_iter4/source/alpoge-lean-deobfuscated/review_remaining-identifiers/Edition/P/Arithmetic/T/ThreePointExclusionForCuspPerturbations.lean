/- Reading edition
Combines Taylor estimates, quadratic interpolation and integer determinant rigidity to
exclude three nearby lattice points with small values of a perturbed y(x³ − ry²).
-/

module
public import P.Arithmetic.W.WeightedCubicLocalEstimates
public import P.Arithmetic.S.SecondTaylorLowerBoundOnTangent

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
namespace CuspThreePointExclusion

theorem one_le_abs_sub_int_cast {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem quadratic_coeff_bound_three_points {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have hbNe : b ≠ 0 := by rintro rfl; norm_num at hb
  have hSubNe : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have hSubNeRev : b - a ≠ 0 := by intro h; apply hSubNe; linarith
  have hDecomp60 : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [hDecomp60]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem linear_coeff_bound_two_points {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have hDecomp60 : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, hDecomp60]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have hXLeMul : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem first_order_taylor_shift_bound {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ coeffBound16 : ℝ, 0 ≤ coeffBound16 ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → inScaledBox e s u₀ v₀ →
      |evalBivariate3 (leadingCoeffs r + γ) u₀ v₀| ≤ s ^ 27 →
      |evalBivariate3 (leadingCoeffs r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |bivariateTaylorCoeff (leadingCoeffs r + γ) 1 0 u₀ v₀ * a + bivariateTaylorCoeff (leadingCoeffs r + γ) 0 1 u₀ v₀ * b| ≤
        coeffBound16 * a ^ 2 * s ^ 30 := by
  have hW : HasWeightedDegreeBound (leadingCoeffs r + γ) 54 := (leadingCoeffs_weighted r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * weightedAbsCoeffSum (leadingCoeffs r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have hCNonneg : 0 ≤ C := by have := weighted_coeff_sum_nonneg (leadingCoeffs r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs hSpec102 h0 h1 hAbsAGe ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at hAbsAGe
  have hAbsPos6 : 0 < |a| := by linarith
  obtain ⟨hu, hWitness⟩ := hSpec102.abs_coords_le he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ hAbsPos6]
    linarith
  have key := abs_line_taylor_remainder_le hW (N := 2) (by norm_num) hK hK₂ hs hu hWitness hm ha
  rw [line_taylor_truncation_two, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have hLinear16 :
      (bivariateTaylorCoeff (leadingCoeffs r + γ) 1 0 u₀ v₀
          + bivariateTaylorCoeff (leadingCoeffs r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = bivariateTaylorCoeff (leadingCoeffs r + γ) 1 0 u₀ v₀ * a
          + bivariateTaylorCoeff (leadingCoeffs r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [hLinear16] at key
  have hCe : 20 * weightedAbsCoeffSum (leadingCoeffs r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have hOneLeSq : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have hPowLeSqMul : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) hOneLeSq
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem abs_det_le_half_of_linear_form_bounds {a a' b b' err2 errPrime coeffBound16 c s r e : ℝ} (hs : 0 < s) (hCoeffNonneg12 : 0 ≤ coeffBound16)
    (hPos69 : 0 < r * e ^ 2) (h₁ : |err2 * a + errPrime * b| ≤ coeffBound16 * a ^ 2 * s ^ 30)
    (h₂ : |err2 * a' + errPrime * b'| ≤ coeffBound16 * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |errPrime|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * coeffBound16 * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have hCrossIdentity : (a * b' - a' * b) * errPrime =
      a * (err2 * a' + errPrime * b') - a' * (err2 * a + errPrime * b) := by ring
  have hCsNonneg : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have hAbsAMulSq : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have hAbsAPrimeMulSq : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |errPrime| ≤ 2 * coeffBound16 * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, hCrossIdentity]
    calc _ ≤ |a * (err2 * a' + errPrime * b')| + |a' * (err2 * a + errPrime * b)| := abs_sub _ _
      _ ≤ |a| * (coeffBound16 * a' ^ 2 * s ^ 30) + |a'| * (coeffBound16 * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = coeffBound16 * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ coeffBound16 * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * coeffBound16 * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |errPrime| := by gcongr
      _ ≤ 2 * coeffBound16 * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem quadratic_fit_coeff_bounds {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (hC3Nonneg : 0 ≤ C₃)
    (hAbsAGe : 1 ≤ |a|) (hValGe : 1 ≤ |a'|) (hDiffGe : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (hSLarge6 : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H hOneLeAbsT ht hH hj
    have hTSqLe : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) hOneLeAbsT
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ hAbsAGe ha h₁ j₁
  have hq₂ := hq a' H₂ hValGe ha' h₂ j₂
  have hH0Le : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := quadratic_coeff_bound_three_points hAbsAGe hValGe hDiffGe hH0Le hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := linear_coeff_bound_two_points hAbsAGe hH0Le hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have hXNonneg : 0 ≤ X := (abs_nonneg _).trans hH0Le
  refine ⟨?_, by linarith⟩
  have hSLePow : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right hXNonneg (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem exclude_three_small_scaled_values {γ : ℕ → ℕ → ℝ} (hγ : HasWeightedDegreeBound γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      inScaledBox e s u₀ v₀ → inScaledBox e s (u₀ + a) (v₀ + b) → inScaledBox e s (u₀ + a') (v₀ + b') →
      |evalBivariate3 (leadingCoeffs r + γ) u₀ v₀| ≤ s ^ 27 →
      |evalBivariate3 (leadingCoeffs r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |evalBivariate3 (leadingCoeffs r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, hK2Spec⟩ := v_gap_le_of_u_gap hγ hr he
  obtain ⟨s₃, hs₃, hs3Spec⟩ := v_derivative_lower_bound hγ hr he
  obtain ⟨coeffBound16, hCoeffNonneg12, hLinear16⟩ := first_order_taylor_shift_bound hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, hKappaSpec⟩ := second_derivative_lower_bound_on_tangent hγ hr he
  have hW : HasWeightedDegreeBound (leadingCoeffs r + γ) 54 := (leadingCoeffs_weighted r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, hC3Def⟩ : ∃ C : ℝ, C = 20 * weightedAbsCoeffSum (leadingCoeffs r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have hCThreeNonneg2 : 0 ≤ C₃ := by rw [hC3Def]; have := weighted_coeff_sum_nonneg (leadingCoeffs r + γ); positivity
  have hPos69 : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (coeffBound16 + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have hCLeAux : c ≤ r * e ^ 2 / (4 * (coeffBound16 + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * coeffBound16 * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (coeffBound16 + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hCLeAux; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * coeffBound16 * c ^ 3 ≤ 2 * coeffBound16 * c := by gcongr
      _ ≤ 2 * (coeffBound16 + 1) * c := by gcongr; linarith
      _ = (4 * (coeffBound16 + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ hAbsAGe hValGe hDiffGe ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, hWitness⟩ := hb₀.abs_coords_le he hs1
  have hBBound : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := hK2Spec s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using hAbsAGe)
      (by simpa using ha.trans hcs)
    simpa using this
  have hBPrimeBound : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := hK2Spec s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using hValGe)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := hLinear16 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ hAbsAGe (ha.trans hcs) hBBound
  have hl₂ := hLinear16 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ hValGe (ha'.trans hcs) hBPrimeBound
  have hT := hs3Spec s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (abs_det_le_half_of_linear_form_bounds hs0 hCoeffNonneg12 hPos69 hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at hAbsAGe
  have hAbsPos6 : 0 < |a| := by linarith
  obtain ⟨m, hmDef⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [hmDef]; exact div_mul_cancel₀ b ha0
  have hSlopeMul : m * a' = b' := by
    rw [hmDef, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [hmDef, abs_div, div_le_iff₀ hAbsPos6]; linarith
  have j₁ := abs_line_taylor_remainder_le hW (N := 3) (by norm_num) hK hK₂ hs1 hu hWitness hm (ha.trans hcs)
  have j₂ := abs_line_taylor_remainder_le hW (N := 3) (by norm_num) hK hK₂ hs1 hu hWitness hm (ha'.trans hcs)
  rw [line_taylor_truncation_three, hmb, ← hC3Def] at j₁
  rw [line_taylor_truncation_three, hSlopeMul, ← hC3Def] at j₂
  obtain ⟨hp₁, hp₂⟩ := quadratic_fit_coeff_bounds hs1 hc1 hCThreeNonneg2 hAbsAGe hValGe hDiffGe ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := hKappaSpec s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have hConstLtPow : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at hConstLtPow
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem int_det_eq_zero_of_abs_le_half (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra hNonzero
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast hNonzero
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end CuspThreePointExclusion

open CuspThreePointExclusion in
theorem three_point_cusp_value_bound : TwoThirdsTripleSpread := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := exclude_three_small_scaled_values (coeffVal_weighted hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj hzSpec hSpec102 => ?_⟩
  by_contra hNonzero
  simp only [not_exists, not_lt] at hNonzero
  have hYNonneg : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, hsDef⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hsDef ▸ Real.rpow_nonneg hYNonneg _
  have hRpowPow : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [hsDef, ← Real.rpow_natCast, ← Real.rpow_mul hYNonneg, hx]
    congr 1
    ring
  have hYEqPow : Y = s ^ 12 := by rw [← hRpowPow 12 1 (by norm_num), Real.rpow_one]
  have hYSixth : Y ^ (1 / 6 : ℝ) = s ^ 2 := hRpowPow 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := hRpowPow 18 _ (by norm_num)
  have hYNineQuarter : Y ^ (9 / 4 : ℝ) = s ^ 27 := hRpowPow 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [hYEqPow] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [hYSixth] at hzSpec
  rw [h32, hYEqPow] at hSpec102
  rw [hYNineQuarter] at hNonzero
  have hzCond : ∀ i, inScaledBox e s ((z i).1 : ℝ) ((z i).2 : ℝ) := hSpec102
  have hEvalBound : ∀ i, |evalBivariate3 (leadingCoeffs r + realCoeffs g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← cast_cusp_val_eq_eval_bivariate hg]
    exact hNonzero i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨hzSpec i j, hzSpec j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (hzCond 0) ?_ ?_ (hEvalBound 0) ?_ ?_
    (one_le_abs_sub_int_cast (hne' 1 0 (by decide))) (one_le_abs_sub_int_cast (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert hzCond 1 using 1 <;> ring
  · convert hzCond 2 using 1 <;> ring
  · convert hEvalBound 1 using 3 <;> ring
  · convert hEvalBound 2 using 3 <;> ring
  · convert one_le_abs_sub_int_cast (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := int_det_eq_zero_of_abs_le_half ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end ArithmeticCore.Deduction2.BinaryValues2
