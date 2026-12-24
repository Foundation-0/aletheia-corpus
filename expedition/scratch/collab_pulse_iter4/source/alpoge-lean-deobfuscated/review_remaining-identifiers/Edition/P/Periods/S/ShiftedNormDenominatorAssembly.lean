/- Reading edition
Combines denominator clearing, addition certificates and separable relation bounds to
produce a common denominator with explicitly bounded logarithm for level four theta
charts.
-/

import P.Periods.G.GeneralPipelineStatements
import P.Periods.L.LevelScalingOfCharacteristics

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

namespace DenominatorShift

theorem integral_multiple_mul {c : AlgNumbers} {n : ℕ} (h : isIntegralDivisorOf c n) (a : ℕ) : isIntegralDivisorOf c (a * n) := by
  obtain ⟨c', hc', e⟩ := h
  exact ⟨a * c', (isIntegral_natCast a).mul hc', by rw [Nat.cast_mul, ← e]; ring⟩

theorem addition_certificate_mul [Algebra AlgNumbers ℂ] {W ι : Type} [Add W] [Fintype ι] {p : W → ι → ℂ} {n : ℕ}
    (h : HasIntegralAdditionLaw p n) (k : ℕ) : HasIntegralAdditionLaw p (n * k) := by
  obtain ⟨S, T, hS, hT, h⟩ := h
  refine ⟨S, fun t a => k * T t a, hS, fun t a => (isIntegral_natCast k).mul (hT t a), fun b c => ?_⟩
  obtain ⟨y, h1, h2⟩ := h b c
  refine ⟨y, h1, fun t => ?_⟩
  rw [Nat.cast_mul, mul_comm (n : ℂ), mul_assoc, h2 t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast, mul_assoc]

theorem chart_bounds_mul [Algebra AlgNumbers ℂ] {W ι : Type} {G : ℕ} {p : W → ι → ℂ} {f : Option (Fin G) → ι}
    {L : ComplexSubfield} {δ n : ℕ} {u₀ : Fin G → ℤ} {l : ι → MvPolynomial (Fin G) AlgNumbers}
    {Φ : ι → (MvPolynomial (Fin G) AlgNumbers)[X]}
    (h : ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds p f L δ n u₀ l Φ) (a : ℕ) :
    ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds p f L δ (a * n) u₀ l Φ := by
  intro i
  obtain ⟨⟨baseDeg, de, hDegLe, le, r, s, q, hrs, e, hEval⟩, ev⟩ := h i
  exact ⟨⟨baseDeg, de, hDegLe, integral_multiple_mul le a, r, s, q, hrs, e, integral_multiple_mul hEval a⟩, ev⟩

theorem theta_level_four_eq_scaled {G M c : ℕ} (c₀ : 0 < c) (h : c * 4 = M) {Ω : Matrix (Fin G) (Fin G) ℂ} (hPos22 : Ω.IsSymm)
    (b : LayeredIndex (Fin G) 4) : trivialAbelianVariety 4 Ω 0 b = thetaNullValue M Ω (LevelScaling.scaleIndex c₀ h b) := by
  simp [thetaNullValue, trivialAbelianVariety, jetMatrix, LevelScaling.point_scale_index, sym, jets_none_eq_theta hPos22, PiIExponential.ex_zero]

theorem card_layeredIndex (G : ℕ) : Fintype.card (LayeredIndex (Fin G) 4) = 16 ^ G := by
  simp [Fintype.card_prod, ← mul_pow]

theorem exists_denominator_house_bound (hC : DenominatorClearingStatement) {L : ComplexSubfield} [NumberField L] {κ : Type} [Finite κ] (y : κ → L) :
    ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y) := by
  have := Fintype.ofFinite κ
  by_cases hy : y = 0
  · refine ⟨1, one_ne_zero, fun i => ?_⟩
    simp only [hy, Pi.zero_apply, mul_zero]
    exact ⟨isIntegral_zero, by simp [house]⟩
  · exact (hC L κ y).1 hy

theorem exists_addition_certificate_bound [Algebra AlgNumbers ℂ] (hA : additionCertificateStatement) (hC : DenominatorClearingStatement) {G M : ℕ} {L : ComplexSubfield} [NumberField L]
    (z : AlgebraicThetaPoint G M L) (hz : z.i = base_proof L) (hM : 4 ∣ M) (M₀ : M ≠ 0) :
    ∃ m : ℕ, m ≠ 0 ∧ Real.log m ≤ 16 ^ G * (finrank ℚ L * (2 * logHeight z.y)) ∧
      HasIntegralAdditionLaw (levelFourTheta z.Ω) (4 ^ G * m ^ 2) := by
  obtain ⟨c, rfl⟩ := hM
  have c₀ : 0 < c := Nat.pos_of_ne_zero fun h => M₀ (by rw [h])
  have e : c * 4 = 4 * c := mul_comm _ _
  obtain ⟨d, d₀, hd⟩ := exists_denominator_house_bound hC z.y
  let y : LayeredIndex (Fin G) 4 → L := fun b => d * z.y (LevelScaling.scaleIndex c₀ e b)
  have hy : ∀ b, IsIntegral ℤ (y b) ∧ house (y b) ≤ Real.exp (2 * logHeight z.y) := fun b => hd _
  obtain ⟨m, m₀, hm, hMBound⟩ := (hC L _ y).2 _ (by have := logHeight_nonneg z.y; positivity) hy
  refine ⟨m, m₀, by rw [card_layeredIndex] at hm; exact_mod_cast hm, hA G z.Ω (fun b => (y b : AlgNumbers)) m z.siegelProof ?_ fun b =>
    ⟨by simpa using (hy b).1.algebraMap (B := AlgNumbers), fun h => hMBound b fun h' => h (by simp [h'])⟩⟩
  obtain ⟨κ, hKappaNeZero, hκ⟩ := z.hMatchesClass
  refine ⟨κ / z.i d, div_ne_zero hKappaNeZero ((map_ne_zero z.i).2 d₀), funext fun b => ?_⟩
  rw [theta_level_four_eq_scaled c₀ e z.siegelProof.1, hκ]
  have : z.i d ≠ 0 := (map_ne_zero z.i).2 d₀
  simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, y]
  rw [hz] at this ⊢
  simp only [base_proof, RingHom.comp_apply, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
    map_mul] at this ⊢
  field_simp

theorem relation_poly_const_mul {L : ComplexSubfield} {G δ : ℕ} (d : L) (v : (Fin δ → Option (Option (Fin G))) → L) :
    relationPolynomial2 (fun m => d * v m) = .C (.C (d : AlgNumbers)) * relationPolynomial2 v := by
  simp only [relationPolynomial2, Finset.mul_sum, IntermediateField.coe_mul, map_mul, mul_assoc]

theorem separable_relation_poly_const_mul {L : ComplexSubfield} {G δ : ℕ} {d : L} (d₀ : d ≠ 0)
    {v : (Fin δ → Option (Option (Fin G))) → L}
    (h : isSeparableNonconstant (relationPolynomial2 v)) : isSeparableNonconstant (relationPolynomial2 fun m => d * v m) := by
  have c₀ : (MvPolynomial.C (d : AlgNumbers) : MvPolynomial (Fin G) AlgNumbers) ≠ 0 := by simpa using d₀
  rw [relation_poly_const_mul]
  refine ⟨by rw [Polynomial.natDegree_C_mul c₀]; exact h.1, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C]
  refine Polynomial.Separable.unit_mul (Polynomial.isUnit_C.2 (Ne.isUnit ?_)) h.2
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 c₀

theorem exists_chart_bounds_denominator [Algebra AlgNumbers ℂ] (hC : DenominatorClearingStatement) (hR : separableRelationStatement) (hM : integralSpecializationStatement) {G M : ℕ}
    {L : ComplexSubfield} [NumberField L] (z : AlgebraicThetaPoint G M L) (hz : z.i = base_proof L) (M₀ : M ≠ 0)
    (hdvd : 4 * (relationDegree2 G 4).factorial ∣ M) {f : Option (Fin G) → LayeredIndex (Fin G) 4} (hf : NoHomogeneousRelation z.Ω f)
    {D : ℕ}
    (hD : finrank ℚ L ≤ D) : ∃ k : ℕ, k ≠ 0 ∧
      Real.log k ≤ ((G + relationDegree2 G 4 + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
        (1 + 2 * ((G + 2 : ℝ) ^ relationDegree2 G 4 *
          ((G + 2 : ℝ) ^ relationDegree2 G 4 * D + relationDegree2 G 4 * logHeight z.y))) ∧
      ∃ u₀ l Φ, ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds (levelFourTheta z.Ω) f L (relationDegree2 G 4) k u₀ l Φ := by
  set δ := relationDegree2 G 4
  set A : ℝ := (G + 2 : ℝ) ^ δ
  set H : ℝ := 2 * (A * (A * D + δ * logHeight z.y))
  have h₀ := logHeight_nonneg z.y
  have A₀ : 0 ≤ A := by positivity
  have hExistsVec : ∀ i, ∃ v : (Fin δ → Option (Option (Fin G))) → L, isSeparableNonconstant (relationPolynomial2 v) ∧
      (∀ m, IsIntegral ℤ (v m) ∧ house (v m) ≤ Real.exp H) ∧ ∀ b, levelFourTheta z.Ω b (f none) ≠ 0 →
        (relationPolynomial2 v).eval₂ (MvPolynomial.aeval (coordinateRatio5 (levelFourTheta z.Ω) f b)).toRingHom
          (chartRatio (levelFourTheta z.Ω) f b i) = 0 := by
    intro i
    obtain ⟨v, sep, ht, ev⟩ := hR G M L z hz M₀ hdvd f i hf
    have v₀ : v ≠ 0 := by
      rintro rfl
      simp [relationPolynomial2, isSeparableNonconstant] at sep
    obtain ⟨d, d₀, hd⟩ := (hC L _ v).1 v₀
    refine ⟨fun m => d * v m, separable_relation_poly_const_mul d₀ sep, fun m => ⟨(hd m).1, (hd m).2.trans ?_⟩, fun b hb => ?_⟩
    · have hF : (finrank ℚ L : ℝ) ≤ D := by exact_mod_cast hD
      simp only [H]
      gcongr
      calc logHeight v ≤ A * (A * finrank ℚ L + δ * logHeight z.y) := ht
        _ ≤ A * (A * D + δ * logHeight z.y) := by gcongr
    · rw [relation_poly_const_mul, Polynomial.eval₂_mul, ev b hb, mul_zero]
  choose v hExistsVec using hExistsVec
  obtain ⟨u₀, k, k₀, hk, heq⟩ := hM L (LayeredIndex (Fin G) 4) G δ (G + δ + 16 ^ G + D) H v
    (by rw [card_layeredIndex]; linarith) (by positivity) fun i => ⟨(hExistsVec i).1, (hExistsVec i).2.1⟩
  refine ⟨k, k₀, by exact_mod_cast hk, u₀, fun i => (relationPolynomial2 (v i)).leadingCoeff,
    fun i => (relationPolynomial2 (v i)).integralNormalization, fun i => ⟨heq i, fun b hb => ?_⟩⟩
  rw [show MvPolynomial.aeval (coordinateRatio5 (levelFourTheta z.Ω) f b) (relationPolynomial2 (v i)).leadingCoeff =
      (MvPolynomial.aeval (coordinateRatio5 (levelFourTheta z.Ω) f b)).toRingHom (relationPolynomial2 (v i)).leadingCoeff from rfl,
    Polynomial.integralNormalization_eval₂_leadingCoeff_mul (hExistsVec i).1.1, (hExistsVec i).2.2 b hb, mul_zero]

theorem log_denominator_combined_bound {G D δ : ℕ} {F h lm logK : ℝ} (hF : F ≤ D) (hF0 : 0 ≤ F) (h₀ : 0 ≤ h)
    (hm : lm ≤ 16 ^ G * (F * (2 * h)))
    (hk : logK ≤ ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ 9 *
      (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))) :
    G * Real.log 4 + 2 * lm + logK ≤
      ((G + δ + 16 ^ G + D : ℕ) + 2 : ℝ) ^ (2 * (G + δ + 16 ^ G + D) + 14) * (1 + h) := by
  set t := G + δ + 16 ^ G + D with ht
  set T : ℝ := (t : ℝ) + 2 with hT
  have hCastLeT : (t : ℝ) ≤ T := by linarith
  have hTwoLeT : 2 ≤ T := by have : (0 : ℝ) ≤ t := t.cast_nonneg; linarith
  have hTNonneg : 0 ≤ T := by linarith
  have hGLeT : (G : ℝ) ≤ t := by exact_mod_cast (le_add_right (le_add_right (le_add_right le_rfl)) : G ≤ t)
  have hG : (G : ℝ) ≤ T := hGLeT.trans hCastLeT
  have hD : (D : ℝ) ≤ T := le_trans (by exact_mod_cast (le_add_left le_rfl : D ≤ t)) hCastLeT
  have hDeltaLeT2 : δ ≤ t := le_add_right (le_add_right (le_add_left le_rfl))
  have hδ : (δ : ℝ) ≤ T := le_trans (by exact_mod_cast hDeltaLeT2) hCastLeT
  have hPowLeT : (16 : ℝ) ^ G ≤ T := le_trans (by exact_mod_cast (le_add_right (le_add_left le_rfl) : 16 ^ G ≤ t)) hCastLeT
  have hFourLeSq : 4 ≤ T ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hTwoLeT 2
    norm_num at this
    exact this
  set X : ℝ := 1 + h with hX
  have hOneLeX : 1 ≤ X := by linarith
  set P : ℝ := T ^ t with hP
  have hOneLeP : 1 ≤ P := one_le_pow₀ (by linarith)
  have hOneLePSq : 1 ≤ P ^ 2 := one_le_pow₀ hOneLeP
  have hA : (G + 2 : ℝ) ^ δ ≤ P :=
    (pow_le_pow_left₀ (by positivity) (by linarith) δ).trans (pow_le_pow_right₀ (by linarith) hDeltaLeT2)
  have hPowNonneg : 0 ≤ (G + 2 : ℝ) ^ δ := by positivity
  have hDNonneg : (0 : ℝ) ≤ D := D.cast_nonneg
  have hSumLeProd : (G + 2 : ℝ) ^ δ * D + δ * h ≤ P * T * X := by
    have e1 : (G + 2 : ℝ) ^ δ * D ≤ P * T := mul_le_mul hA hD hDNonneg (by linarith)
    have e2 : (δ : ℝ) * h ≤ P * T * h := by
      have : (δ : ℝ) ≤ P * T := hδ.trans (le_mul_of_one_le_left hTNonneg hOneLeP)
      exact mul_le_mul_of_nonneg_right this h₀
    have hCoordEq19 : P * T * X = P * T + P * T * h := by rw [hX]; ring
    linarith
  have hH : 1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)) ≤ T ^ 3 * P ^ 2 * X := by
    have e1 : (G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h) ≤ P * (P * T * X) :=
      mul_le_mul hA hSumLeProd (by positivity) (by linarith)
    have e2 : (1 : ℝ) ≤ P ^ 2 * (T * X) := by
      have : (1 : ℝ) ≤ T * X := by
        have := mul_le_mul hTwoLeT hOneLeX zero_le_one hTNonneg
        linarith
      have := mul_le_mul hOneLePSq this zero_le_one (by positivity)
      linarith
    have hCoordEq19 : 3 * T ≤ T ^ 3 := by
      have := mul_le_mul_of_nonneg_left hFourLeSq hTNonneg
      have e : T ^ 3 = T * T ^ 2 := by ring
      linarith
    have hIterBound12 := mul_le_mul_of_nonneg_right hCoordEq19 (by positivity : (0 : ℝ) ≤ P ^ 2 * X)
    have hAssocP : P * (P * T * X) = P ^ 2 * (T * X) := by ring
    have hAssocT : 3 * T * (P ^ 2 * X) = 3 * (P ^ 2 * (T * X)) := by ring
    have hAssocCube : T ^ 3 * (P ^ 2 * X) = T ^ 3 * P ^ 2 * X := by ring
    linarith
  have hlk : logK ≤ T ^ 12 * P ^ 2 * X := by
    refine hk.trans ?_
    calc T ^ 9 * (1 + 2 * ((G + 2 : ℝ) ^ δ * ((G + 2 : ℝ) ^ δ * D + δ * h)))
        ≤ T ^ 9 * (T ^ 3 * P ^ 2 * X) := by gcongr
      _ = T ^ 12 * P ^ 2 * X := by ring
  have hlm : 2 * lm ≤ 4 * T ^ 2 * X := by
    have e1 : (16 : ℝ) ^ G * (F * (2 * h)) ≤ T * (T * (2 * h)) := by
      gcongr
      exact hF.trans hD
    have e2 : 4 * T ^ 2 * h ≤ 4 * T ^ 2 * X := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hCoordEq19 : T * (T * (2 * h)) = 2 * T ^ 2 * h := by ring
    linarith
  have hGLogLe : G * Real.log 4 ≤ 3 * T ^ 2 * X := by
    have e1 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
    have e2 : (G : ℝ) * Real.log 4 ≤ T * 3 := mul_le_mul hG e1 (Real.log_nonneg (by norm_num)) hTNonneg
    have hCoordEq19 : T ≤ T ^ 2 := by
      have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ T) hTNonneg
      have e : T ^ 2 = T * T := by ring
      linarith
    have hIterBound12 : 3 * T ^ 2 ≤ 3 * T ^ 2 * X := le_mul_of_one_le_right (by positivity) hOneLeX
    linarith
  have key : 7 * T ^ 2 ≤ T ^ 12 * P ^ 2 := by
    have a2 : (7 : ℝ) ≤ T ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hTwoLeT 10)
    calc 7 * T ^ 2 ≤ T ^ 10 * T ^ 2 := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ ≤ T ^ 10 * T ^ 2 * P ^ 2 := le_mul_of_one_le_right (by positivity) hOneLePSq
      _ = T ^ 12 * P ^ 2 := by ring
  have hTwoMulLe : 2 * (T ^ 12 * P ^ 2) ≤ T ^ 14 * P ^ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (2 : ℝ) ≤ T ^ 2)
      (by positivity : (0 : ℝ) ≤ T ^ 12 * P ^ 2)
    have e : T ^ 14 * P ^ 2 = T ^ 2 * (T ^ 12 * P ^ 2) := by ring
    linarith
  have fin : T ^ (2 * t + 14) = T ^ 14 * P ^ 2 := by rw [pow_add, pow_mul', ← hP, mul_comm]
  rw [fin]
  have hKeyMulX := mul_le_mul_of_nonneg_right key (by linarith : (0 : ℝ) ≤ X)
  have hMulX := mul_le_mul_of_nonneg_right hTwoMulLe (by linarith : (0 : ℝ) ≤ X)
  have e1 : 3 * T ^ 2 * X + 4 * T ^ 2 * X = 7 * T ^ 2 * X := by ring
  have e2 : 2 * (T ^ 12 * P ^ 2) * X = 2 * (T ^ 12 * P ^ 2 * X) := by ring
  linarith

end DenominatorShift

open DenominatorShift in
theorem exists_shift_large_norm_denominator : additionCertificateStatement → DenominatorClearingStatement → separableRelationStatement → integralSpecializationStatement → AuxiliaryChartBound := by
  intro hA hC hR hM _ G M L _ z hz M₀ hdvd f D hf hD
  obtain ⟨m, m₀, hm, hMSpec⟩ := exists_addition_certificate_bound hA hC z hz (dvd_trans (dvd_mul_right 4 _) hdvd) M₀
  obtain ⟨k, k₀, hk, u₀, l, Φ, heq⟩ := exists_chart_bounds_denominator hC hR hM z hz M₀ hdvd hf hD
  refine ⟨4 ^ G * m ^ 2 * k, mul_ne_zero (mul_ne_zero (pow_ne_zero _ four_ne_zero) (pow_ne_zero _ m₀)) k₀, ?_,
    addition_certificate_mul hMSpec k, u₀, l, Φ, chart_bounds_mul heq _⟩
  have e : Real.log ((4 ^ G * m ^ 2 * k : ℕ) : ℝ) = G * Real.log 4 + 2 * Real.log m + Real.log k := by
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast k₀), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  have key := log_denominator_combined_bound (δ := relationDegree2 G 4) (by exact_mod_cast hD) (Nat.cast_nonneg _)
    (logHeight_nonneg z.y) hm hk
  rw [e, denominatorExponentBound]
  push_cast at key ⊢
  exact key

end PeriodLatticeRealization.UniformExplicitBoundsForm
