/- Reading edition
Combines local control of period coordinates and discriminant weights with a holomorphic
mean-value estimate to derive a weighted pointwise bound.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.Hyperbolic2

private lemma sq_norm_nonneg4 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma norm_sq_le_card_mul_sup_norm_sq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    normSq2 v ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  unfold normSq2
  calc ∑ k, ‖v k‖ ^ 2 ≤ ∑ _k : ι, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v k) 2
    _ = Fintype.card ι * ‖v‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sup_norm_sq_le_norm_sq5 {ι : Type} [Fintype ι] (v : ι → ℂ) : ‖v‖ ^ 2 ≤ normSq2 v := by
  have hle : ‖v‖ ≤ Real.sqrt (normSq2 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [← Real.sqrt_sq (norm_nonneg (v k))]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => ‖v k‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ k))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (normSq2 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = normSq2 v := Real.sq_sqrt (sq_norm_nonneg4 v)

private lemma sq_norm_le_of_half_close {ι : Type} [Fintype ι] (u v : ι → ℂ) (hWitness : 1 ≤ ‖v‖)
    (huv : ‖v - u‖ ≤ 1 / 2) : normSq2 u ≤ 9 / 4 * Fintype.card ι * normSq2 v := by
  have hu : ‖u‖ ≤ 3 / 2 * ‖v‖ := by
    have := norm_sub_norm_le u v
    rw [norm_sub_rev] at this
    linarith
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc normSq2 u ≤ Fintype.card ι * ‖u‖ ^ 2 := norm_sq_le_card_mul_sup_norm_sq u
    _ ≤ Fintype.card ι * (3 / 2 * ‖v‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) hcard
    _ = 9 / 4 * Fintype.card ι * ‖v‖ ^ 2 := by ring
    _ ≤ 9 / 4 * Fintype.card ι * normSq2 v :=
        mul_le_mul_of_nonneg_left (sup_norm_sq_le_norm_sq5 v) (by positivity)

private lemma sq_norm_le_of_dist_lt_one {n : ℕ} {ξ y : ComplexVec n} (h : dist ξ y < 1) :
    normSq2 ξ ≤ 2 * normSq2 y + 2 * n := by
  have hk : ∀ k, ‖ξ k‖ ^ 2 ≤ 2 * ‖y k‖ ^ 2 + 2 := by
    intro k
    have h1 : ‖ξ k - y k‖ < 1 :=
      calc ‖ξ k - y k‖ = ‖(ξ - y) k‖ := rfl
        _ ≤ ‖ξ - y‖ := norm_le_pi_norm _ k
        _ < 1 := by rwa [← dist_eq_norm]
    have h2 : ‖ξ k‖ ≤ ‖y k‖ + 1 := by
      have := norm_sub_norm_le (ξ k) (y k)
      linarith
    have h3 : ‖ξ k‖ ^ 2 ≤ (‖y k‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖y k‖ - 1)]
  unfold normSq2
  calc ∑ k, ‖ξ k‖ ^ 2 ≤ ∑ k, (2 * ‖y k‖ ^ 2 + 2) := Finset.sum_le_sum fun k _ => hk k
    _ = 2 * ∑ k, ‖y k‖ ^ 2 + 2 * n := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma period_coordinates_zero_eq_one {n N e : ℕ} (Z : PeriodRepresentation n)
    (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)) (hX : X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e))
    {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) : Z.normalizedPolynomialEval X e p 0 = 1 := by
  simp only [PeriodRepresentation.normalizedPolynomialEval, evalAt4, hX]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ hp.2)

private lemma one_le_norm_and_norm_sq_of_first_coord {n N e : ℕ} (Z : PeriodRepresentation n)
    (X : Fin (N + 1) → Polynomial (MvPolynomial (Fin n) ℂ)) (hX : X 0 = Polynomial.C (Z.additional_joint_input_proof ^ e))
    {p : ComplexVec n × ℂ} (hp : p ∈ Z.periodPoints2) : 1 ≤ ‖Z.normalizedPolynomialEval X e p‖ ∧ 1 ≤ normSq2 (Z.normalizedPolynomialEval X e p) := by
  have h0 := norm_le_pi_norm (Z.normalizedPolynomialEval X e p) 0
  rw [period_coordinates_zero_eq_one Z X hX hp, norm_one] at h0
  refine ⟨h0, ?_⟩
  calc (1 : ℝ) = 1 ^ 2 := (one_pow 2).symm
    _ ≤ ‖Z.normalizedPolynomialEval X e p‖ ^ 2 := pow_le_pow_left₀ zero_le_one h0 2
    _ ≤ normSq2 (Z.normalizedPolynomialEval X e p) := sup_norm_sq_le_norm_sq5 _

private lemma one_le_period_weight_mul_bound {n : ℕ} (a : ℕ) (Z : PeriodRepresentation n) {ξ y : ComplexVec n} {c : ℝ} (hc : 0 < c)
    (hy : MvPolynomial.eval y Z.additional_joint_input_proof ≠ 0)
    (hd : ‖MvPolynomial.eval y Z.additional_joint_input_proof‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖)
    (hn : 2 + normSq2 ξ ≤ c * (2 + normSq2 y)) :
    1 ≤ Z.scaledEvalPower a ξ * (2 * c ^ a * (2 + normSq2 y) ^ a / ‖MvPolynomial.eval y Z.additional_joint_input_proof‖) ^ a := by
  unfold PeriodRepresentation.scaledEvalPower
  rw [← mul_pow]
  apply one_le_pow₀
  have hδ : 0 < ‖MvPolynomial.eval y Z.additional_joint_input_proof‖ := norm_pos_iff.2 hy
  have hXiPos : 0 < 2 + normSq2 ξ := by linarith [sq_norm_nonneg4 ξ]
  have hYPos : 0 < 2 + normSq2 y := by linarith [sq_norm_nonneg4 y]
  rw [div_mul_div_comm, le_div_iff₀ (mul_pos (pow_pos hXiPos a) hδ), one_mul]
  calc (2 + normSq2 ξ) ^ a * ‖MvPolynomial.eval y Z.additional_joint_input_proof‖
      ≤ (c * (2 + normSq2 y)) ^ a * (2 * ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖) :=
        mul_le_mul (pow_le_pow_left₀ hXiPos.le hn a) hd hδ.le (pow_nonneg (by positivity) a)
    _ = ‖MvPolynomial.eval ξ Z.additional_joint_input_proof‖ * (2 * c ^ a * (2 + normSq2 y) ^ a) := by rw [mul_pow]; ring

private lemma exp_le_of_log_power_bound {w A x y : ℝ} {i j : ℕ} (hx : 0 < x) (hy : 0 < y)
    (hw : w ≤ A + j * Real.log x - i * Real.log y) : Real.exp w ≤ Real.exp A * x ^ j / y ^ i := by
  calc Real.exp w ≤ Real.exp (A + j * Real.log x - i * Real.log y) := Real.exp_le_exp.2 hw
    _ = Real.exp A * x ^ j / y ^ i := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hx,
          Real.exp_log hy]

private lemma pointwise_le_of_weighted_integral (hMeanValue2 : holomorphicMeanValueAndMontel) {n : ℕ} {y : ComplexVec n} {r K : ℝ}
    (hr : 0 < r) (hK : 0 ≤ K) {f : ComplexVec n → ℂ} (hf : DifferentiableOn ℂ f (ball y r))
    {g w : ComplexVec n → ℝ} {B : NNReal} (hB : mass2 (ball y r) (fun ξ => g ξ * ‖f ξ‖ ^ 2) w ≤ B)
    (hSubmean : ∀ ξ ∈ ball y r, ‖f ξ‖ ^ 2 ≤ K * (g ξ * ‖f ξ‖ ^ 2 * Real.exp (-w ξ))) :
    ‖f y‖ ^ 2 * (r ^ 2 * Real.pi) ^ n ≤ K * B := by
  have hMeanValue := ((hMeanValue2 n (ball y r) isOpen_ball).1 f hf).2 y r hr subset_rfl
  have hvol : volume (ball y r) = ENNReal.ofReal ((r ^ 2 * Real.pi) ^ n) := by
    rw [volume_pi_ball y hr]
    simp only [Complex.volume_ball, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hint : ∫⁻ z in ball y r, ENNReal.ofReal (‖f z‖ ^ 2) ≤ ENNReal.ofReal K * B := by
    calc ∫⁻ z in ball y r, ENNReal.ofReal (‖f z‖ ^ 2)
        ≤ ∫⁻ z in ball y r, ENNReal.ofReal K * ENNReal.ofReal (g z * ‖f z‖ ^ 2 * Real.exp (-w z)) := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [← ENNReal.ofReal_mul hK]
          exact ENNReal.ofReal_le_ofReal (hSubmean z hz)
      _ = ENNReal.ofReal K * mass2 (ball y r) (fun ξ => g ξ * ‖f ξ‖ ^ 2) w := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          rfl
      _ ≤ ENNReal.ofReal K * B := by gcongr
  have h1 := hMeanValue.trans hint
  rw [hvol, ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK B.coe_nonneg)] at h1
  exact h1

private lemma clear_radius_and_weight_factors {n a b i j : ℕ} {δ D S ρ c C r H K B eA : ℝ}
    (hδ : 0 < δ) (hD : 0 < D) (hDLe2 : D ≤ 2 * S) (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hr : r = (δ / D ^ b) ^ b) (hNormLe45 : δ ≤ D ^ b)
    (hK : K = eA * (c * S) ^ j * (C / ρ) ^ i * (2 * c ^ a * D ^ a / δ) ^ a)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hEANonneg : 0 ≤ eA)
    (hVolBound3 : H * (r ^ 2 * Real.pi) ^ n ≤ K * B) :
    (δ ^ (n * b + a)) ^ 2 * H * ρ ^ i ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a *
      2 ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) / Real.pi ^ n * S ^ (j + (a ^ 2 + 2 * n * b ^ 2 + a * b)) := by
  have hS : 0 < S := by linarith
  have hQ : 0 < (r ^ 2 * Real.pi) ^ n := by
    rw [hr]; exact pow_pos (mul_pos (pow_pos (pow_pos (div_pos hδ (pow_pos hD b)) b) 2) Real.pi_pos) n
  have hHLe : H ≤ K * B / (r ^ 2 * Real.pi) ^ n := (le_div_iff₀ hQ).2 hVolBound3
  have hRewrite : (δ ^ (n * b + a)) ^ 2 * (K * B / (r ^ 2 * Real.pi) ^ n) * ρ ^ i =
      B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2)) := by
    have hRhoPowNe : ρ ^ i ≠ 0 := pow_ne_zero _ hρ.ne'
    have hDeltaPowNe : δ ^ a ≠ 0 := pow_ne_zero _ hδ.ne'
    have hDPowNe : D ^ (b * b * 2 * n) ≠ 0 := pow_ne_zero _ hD.ne'
    have hπ : Real.pi ^ n ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
    rw [hK, hr]
    simp only [div_pow, ← pow_mul, mul_pow]
    rw [show δ ^ ((n * b + a) * 2) = δ ^ (b * 2 * n) * δ ^ a * δ ^ a by ring,
      show D ^ (a ^ 2 + 2 * n * b ^ 2) = D ^ (a * a) * D ^ (b * b * 2 * n) by ring]
    have hWitness : δ ^ (b * 2 * n) ≠ 0 := pow_ne_zero _ hδ.ne'
    generalize δ ^ a = u at *
    generalize δ ^ (b * 2 * n) = v at *
    generalize D ^ (b * b * 2 * n) = R at *
    generalize ρ ^ i = s at *
    generalize Real.pi ^ n = q at *
    field_simp
  have hT : 0 ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB hEANonneg) (pow_nonneg hc j))
      (pow_nonneg hC i)) (pow_nonneg (mul_nonneg zero_le_two (pow_nonneg hc a)) a))
      (pow_nonneg Real.pi_pos.le n)) (pow_nonneg hS.le j)
  have hbound : δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) ≤ (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) :=
    calc δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) ≤ (D ^ b) ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ.le hNormLe45 a) (pow_nonneg hD.le _)
      _ = D ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := by ring
      _ ≤ (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := pow_le_pow_left₀ hD.le hDLe2 _
  calc (δ ^ (n * b + a)) ^ 2 * H * ρ ^ i
      ≤ (δ ^ (n * b + a)) ^ 2 * (K * B / (r ^ 2 * Real.pi) ^ n) * ρ ^ i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHLe (sq_nonneg _)) (pow_nonneg hρ.le i)
    _ = B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (δ ^ a * D ^ (a ^ 2 + 2 * n * b ^ 2)) := hRewrite
    _ ≤ B * eA * c ^ j * C ^ i * (2 * c ^ a) ^ a / Real.pi ^ n * S ^ j *
        (2 * S) ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) := mul_le_mul_of_nonneg_left hbound hT
    _ = _ := by ring

theorem pointwise_bound_of_period_estimates : PointwiseEstimateStep2 := by
  intro hMeanValue2 hEventual n N e a Z X hX
  obtain ⟨b, hb, hb1⟩ := ((hEventual n (N + 1) e Z X).2.2.and (eventually_ge_atTop 1)).exists
  refine ⟨n * b + a, a ^ 2 + 2 * n * b ^ 2 + a * b, fun h w i j A hh ⟨B, hB⟩ hw => ?_⟩
  have hc0 : (0 : ℝ) < 2 * n + 2 := by positivity
  have hNineNonneg : (0 : ℝ) ≤ 9 / 4 * (N + 1) := by positivity
  refine ⟨B * Real.exp A * (2 * n + 2) ^ j * (9 / 4 * (N + 1)) ^ i * (2 * (2 * n + 2) ^ a) ^ a *
    2 ^ (a ^ 2 + 2 * n * b ^ 2 + a * b) / Real.pi ^ n, fun p hp => ?_⟩
  obtain ⟨hPSpec, -, t, hU, htp, hball⟩ := hb p hp
  have hδ : 0 < ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ := norm_pos_iff.2 hp.2
  have hnp := sq_norm_nonneg4 p.1
  have hD : (0 : ℝ) < 2 + normSq2 p.1 := by linarith
  obtain ⟨hNormBound, hρ⟩ := one_le_norm_and_norm_sq_of_first_coord Z X hX hp
  have hHeightPos : 0 < Z.scaledEvalPower b p.1 := by unfold PeriodRepresentation.scaledEvalPower; exact pow_pos (div_pos hδ (pow_pos hD b)) b
  set K := Real.exp A * ((2 * n + 2) * (1 + normSq2 p.1)) ^ j * (9 / 4 * (N + 1) / normSq2 (Z.normalizedPolynomialEval X e p)) ^ i *
    (2 * (2 * n + 2) ^ a * (2 + normSq2 p.1) ^ a / ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖) ^ a with hK
  have hKNonneg3 : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos A).le
      (pow_nonneg (mul_nonneg hc0.le (by linarith)) j)) (pow_nonneg (div_nonneg hNineNonneg (by linarith)) i))
      (pow_nonneg (div_nonneg (mul_nonneg (by positivity) (pow_nonneg hD.le a)) hδ.le) a)
  have hSubmean : ∀ ξ ∈ ball p.1 (Z.scaledEvalPower b p.1), ‖h (ξ, t ξ)‖ ^ 2 ≤
      K * (Z.scaledEvalPower a ξ * ‖h (ξ, t ξ)‖ ^ 2 * Real.exp (-w (ξ, t ξ))) := by
    intro ξ hξ
    obtain ⟨hXiMem, hXiSpec⟩ := hball ξ hξ
    have hq : (ξ, t ξ) ∈ Z.periodPoints2 := hU.2.2 ξ hξ
    have hLt := sq_norm_le_of_dist_lt_one (lt_of_lt_of_le (mem_ball.1 hξ) hPSpec)
    have hXiEst := sq_norm_nonneg4 ξ
    have hnn : (0 : ℝ) ≤ n * normSq2 p.1 := mul_nonneg (Nat.cast_nonneg n) hnp
    obtain ⟨hRatioA, hQBound⟩ := one_le_norm_and_norm_sq_of_first_coord Z X hX hq
    have hcmp : normSq2 (Z.normalizedPolynomialEval X e p) ≤ 9 / 4 * (N + 1) * normSq2 (Z.normalizedPolynomialEval X e (ξ, t ξ)) := by
      have := sq_norm_le_of_half_close (Z.normalizedPolynomialEval X e p) (Z.normalizedPolynomialEval X e (ξ, t ξ)) hRatioA hXiSpec
      rwa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at this
    have hinv : (normSq2 (Z.normalizedPolynomialEval X e (ξ, t ξ)))⁻¹ ≤ 9 / 4 * (N + 1) / normSq2 (Z.normalizedPolynomialEval X e p) := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have hx : 1 + normSq2 ξ ≤ (2 * n + 2) * (1 + normSq2 p.1) := by nlinarith
    have hExpLe : Real.exp (w (ξ, t ξ)) ≤ Real.exp A * ((2 * n + 2) * (1 + normSq2 p.1)) ^ j *
        (9 / 4 * (N + 1) / normSq2 (Z.normalizedPolynomialEval X e p)) ^ i :=
      calc Real.exp (w (ξ, t ξ)) ≤ Real.exp A * (1 + normSq2 ξ) ^ j / normSq2 (Z.normalizedPolynomialEval X e (ξ, t ξ)) ^ i :=
            exp_le_of_log_power_bound (by linarith) (by linarith) (hw _ hq)
        _ = Real.exp A * (1 + normSq2 ξ) ^ j * (normSq2 (Z.normalizedPolynomialEval X e (ξ, t ξ)))⁻¹ ^ i := by
            rw [inv_pow, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hx j)
              (Real.exp_pos A).le) (pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinv i)
              (pow_nonneg (inv_nonneg.2 (by linarith)) i)
              (mul_nonneg (Real.exp_pos A).le (pow_nonneg (mul_nonneg hc0.le (by linarith)) j))
    have hEst2 := one_le_period_weight_mul_bound a Z hc0 hp.2 hXiMem (by nlinarith)
    have h1 : 1 ≤ (Real.exp A * ((2 * n + 2) * (1 + normSq2 p.1)) ^ j *
        (9 / 4 * (N + 1) / normSq2 (Z.normalizedPolynomialEval X e p)) ^ i) * Real.exp (-w (ξ, t ξ)) :=
      calc (1 : ℝ) = Real.exp (w (ξ, t ξ)) * Real.exp (-w (ξ, t ξ)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_right hExpLe (Real.exp_pos _).le
    have hRewrite2 : K * (Z.scaledEvalPower a ξ * ‖h (ξ, t ξ)‖ ^ 2 * Real.exp (-w (ξ, t ξ))) =
        ‖h (ξ, t ξ)‖ ^ 2 * (((Real.exp A * ((2 * n + 2) * (1 + normSq2 p.1)) ^ j *
          (9 / 4 * (N + 1) / normSq2 (Z.normalizedPolynomialEval X e p)) ^ i) * Real.exp (-w (ξ, t ξ))) *
          (Z.scaledEvalPower a ξ * (2 * (2 * n + 2) ^ a * (2 + normSq2 p.1) ^ a /
            ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖) ^ a)) := by
      rw [hK]; ring
    rw [hRewrite2]
    exact le_mul_of_one_le_right (sq_nonneg _) (one_le_mul_of_one_le_of_one_le h1 hEst2)
  have key := pointwise_le_of_weighted_integral hMeanValue2 hHeightPos hKNonneg3 (hh _ _ hU) (hB _ _ hU) hSubmean
  have hPairEq : (p.1, t p.1) = p := by rw [htp]
  rw [hPairEq] at key
  have hNormLe45 : ‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ ≤ (2 + normSq2 p.1) ^ b := by
    have h' : (‖MvPolynomial.eval p.1 Z.additional_joint_input_proof‖ / (2 + normSq2 p.1) ^ b) ^ b ≤ 1 := hPSpec
    rwa [pow_le_one_iff_of_nonneg (div_nonneg hδ.le (pow_nonneg hD.le b)) (by omega),
      div_le_one (pow_pos hD b)] at h'
  rw [norm_mul, norm_pow, mul_pow]
  exact clear_radius_and_weight_factors hδ hD (by linarith) (by linarith) B.coe_nonneg rfl hNormLe45 hK
    hc0.le hNineNonneg (Real.exp_pos A).le key

end ArithmeticCore.Hyperbolic2
