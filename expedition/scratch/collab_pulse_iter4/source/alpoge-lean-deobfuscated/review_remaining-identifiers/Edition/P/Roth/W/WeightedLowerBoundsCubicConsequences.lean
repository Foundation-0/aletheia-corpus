/- Reading edition
Combines prime selection bounds, parameter existence and auxiliary lower bounds to obtain
weighted ineffective and computable lower bounds, then deduces cubic approximation
exponent consequences via the cubic covariant syzygy.
-/

module
public import P.Roth.P.ParameterReductionStepsMirror
public import P.Arithmetic.C.ComputableBoundsFromUniformExposure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

theorem log_padded_tensor_nonneg2 (Φ : MvPolynomial (Fin 2) ℤ) : 0 ≤ Real.log (binaryCoeffNorm Φ) := by
  rcases Finset.eq_empty_or_nonempty Φ.support with h | ⟨m, hm⟩
  · simp [binaryCoeffNorm, h]
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ |(Φ.coeff m : ℝ)| := by
      have h0 : Φ.coeff m ≠ 0 := MvPolynomial.mem_support_iff.1 hm
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h0
    unfold binaryCoeffNorm
    exact h1.trans (Finset.single_le_sum (f := fun m => |(Φ.coeff m : ℝ)|) (fun i _ => abs_nonneg _) hm)

theorem normalized_shifted_X_nonneg (a b : ℕ) (x y : ℤ) : 0 ≤ weightedPairHeight a b x y :=
  le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)

theorem uniform_coordinate_bounds_mono_beta2 {a b δ : ℕ} {β β' C0 C1 : ℝ} {Φ : MvPolynomial (Fin 2) ℤ} (hβ : β' ≤ β) (hCZeroGeOne : 1 ≤ C0)
    (hCOneNonneg2 : 0 ≤ C1) (h : UniformCoordinateBounds a b δ β' C0 C1 Φ) : UniformCoordinateBounds a b δ β C0 C1 Φ := by
  intro x y hm hX
  have hL := log_padded_tensor_nonneg2 Φ
  have hOneLeLog : 1 ≤ Real.log (weightedPairHeight a b x y) := le_trans (by nlinarith [mul_nonneg hCOneNonneg2 hL]) hX
  have hpos : 0 < weightedPairHeight a b x y := by
    rcases (normalized_shifted_X_nonneg a b x y).lt_or_eq with h0 | h0
    · exact h0
    · rw [← h0, Real.log_zero] at hOneLeLog; linarith
  have hX1 : 1 ≤ weightedPairHeight a b x y := by
    by_contra hc
    push_neg at hc
    have := Real.log_neg hpos hc
    linarith
  exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)) (h x y hm hX)

theorem weighted_ineffective_of_uniform_lower_bound (h : EffectiveWeightedValueBound) : PerFormWeightedValueBound := by
  intro a b δ β hβ hβ' Φ hΦ
  obtain ⟨C0, C1, hC⟩ := h a b δ β hβ hβ'
  refine ⟨C0 + C1 * Real.log (binaryCoeffNorm Φ), fun x y hxy hX => hC Φ hΦ x y hxy ?_⟩
  simpa using hX

theorem exists_small_prime_selection_bound {integerSizeBound : ℕ → ℕ} (hM : gradeExposedConj) (hC : IntegerVanishingReduction integerSizeBound) (k : ℕ) (hk : 3 ≤ k) :
    ∃ J₀ Q : ℕ, PrimeSelectionBound (Fin 3) Unit Unit 2 1 k J₀ Q := by
  obtain ⟨𝒯, hT, h⟩ := hC (Fin 3) Unit Unit 2 1 k (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  obtain ⟨J₀, Q, hH⟩ := exists_common_grade_exposure hM 𝒯 fun T hT' => (hT T hT').1
  exact ⟨_, _, h J₀ Q hH⟩

theorem weighted_uniform_bound_of_prime_selection (hP : AuxiliaryParametersAchievable) (hL : AuxiliaryConstructionImpliesWeightedBound)
    (hk : ∀ k : ℕ, 3 ≤ k → ∃ J₀ Q : ℕ, PrimeSelectionBound (Fin 3) Unit Unit 2 1 k J₀ Q) : EffectiveWeightedValueBound := by
  intro a b δ β hβ hGiven
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hβ
  by_cases hd : 0 < a ∧ a ≤ b ∧ a + b < δ
  · obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hd.1 hd.2.1 hd.2.2 (by linarith)
    obtain ⟨J₀, Q, hC⟩ := hk _ hG.1
    refine ⟨(J₀ : ℝ) + 1, (Q : ℝ) + 1, fun Φ hΦ => uniform_coordinate_bounds_mono_beta2 hn.le ?_ (by positivity)
      (hL a b δ n _ K J₀ Q e μ hd.1 hd.2.1 hd.2.2 hG hN hC Φ hΦ)⟩
    have := (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)
    linarith
  · exact ⟨0, 0, fun Φ hΦ => absurd ⟨hΦ.pos, hΦ.le, hΦ.hundred_le_lam⟩ hd⟩

theorem uniform_coordinate_bounds_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : AuxiliaryParametersAchievable) (hL : AuxiliaryConstructionImpliesWeightedBound) {a b δ n : ℕ}
    (hn : 1 / ((n : ℝ) + 1) ≤ δ - sqrtDegreeSum a b δ) (Φ : MvPolynomial (Fin 2) ℤ) (hΦ : Data2 a b δ Φ) :
    UniformCoordinateBounds a b δ (1 / ((n : ℝ) + 1)) (weightedConstantC0FromBound B a b δ n) (weightedConstantC1FromBound B a b δ n) Φ := by
  obtain ⟨K, e, μ, hG, hN⟩ := hP a b δ n hΦ.pos hΦ.le hΦ.hundred_le_lam hn
  have hThreeLe : 3 ≤ auxiliaryOrderParameter δ n := hG.1
  have hC := hB (Fin 3) Unit Unit 2 1 (auxiliaryOrderParameter δ n) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_unit]; omega) (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega)
  have := hL a b δ n _ K _ _ e μ hΦ.pos hΦ.le hΦ.hundred_le_lam hG hN hC Φ hΦ
  simpa [weightedConstantC0FromBound, weightedConstantC1FromBound] using this

theorem weighted_lower_bound_with_of_vanishing {B : ℕ → ℕ} (hB : uniformIntegerVanishing B) (hP : AuxiliaryParametersAchievable) (hL : AuxiliaryConstructionImpliesWeightedBound) : WeightedValueBoundWithConstants (weightedConstantC0FromBound B) (weightedConstantC1FromBound B) :=
  fun _ _ _ _ hn Φ hΦ => uniform_coordinate_bounds_of_vanishing hB hP hL hn Φ hΦ

theorem computable_aux_prime_bound_last_pair : Computable fun q : ℕ × ℕ × ℕ × ℕ => auxiliaryOrderParameter q.2.2.1 q.2.2.2 := by
  have hδ : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hn : Computable fun q : ℕ × ℕ × ℕ × ℕ => q.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  exact computable_nat_pow (computable_nat_add (computable_nat_add hδ (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) hδ) (computable_nat_const 4)) (computable_nat_add hn (computable_nat_const 1)))) (computable_nat_const 2)) (computable_nat_const 8)

theorem computable_aux_prime_bound : Computable fun q : ℕ × ℕ => auxiliaryOrderParameter q.1 q.2 :=
  computable_nat_pow (computable_nat_add (computable_nat_add Computable.fst (computable_nat_mul (computable_nat_add (computable_nat_mul (computable_nat_const 3) Computable.fst) (computable_nat_const 4))
    (computable_nat_add Computable.snd (computable_nat_const 1)))) (computable_nat_const 2)) (computable_nat_const 8)

theorem weighted_computable_lower_bound_of_with {B : ℕ → ℕ} (modelInst : Computable B) (h : WeightedValueBoundWithConstants (weightedConstantC0FromBound B) (weightedConstantC1FromBound B)) : ComputableWeightedValueBound := by
  have c0 : Computable fun q : ℕ × ℕ × ℕ × ℕ => weightedConstantC0FromBound B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_nat_add (modelInst.comp computable_aux_prime_bound_last_pair) (computable_nat_const 1)
  have c1 : Computable fun q : ℕ × ℕ × ℕ × ℕ => weightedConstantC1FromBound B q.1 q.2.1 q.2.2.1 q.2.2.2 := computable_nat_add (modelInst.comp computable_aux_prime_bound_last_pair) (computable_nat_const 1)
  exact ⟨_, _, c0, c1, fun a b δ n hn Φ hΦ => h a b δ n hn Φ hΦ⟩

theorem form_and_root_computable_bounds_of_with {B : ℕ → ℕ} (modelInst : Computable B) (h : FormAndDysonBoundsWithConstants (homogeneousConstantC0FromWeighted (weightedConstantC0FromBound B)) (homogeneousConstantC1FromWeighted (weightedConstantC1FromBound B))) : ComputableFormAndDysonBounds := by
  have c0 : Computable fun q : ℕ × ℕ => homogeneousConstantC0FromWeighted (weightedConstantC0FromBound B) q.1 q.2 :=
    computable_nat_add (computable_nat_add (computable_nat_add (modelInst.comp computable_aux_prime_bound) (computable_nat_const 1)) (computable_nat_mul (computable_nat_mul (computable_nat_const 4) Computable.fst) (computable_nat_add Computable.snd (computable_nat_const 1))))
      (computable_nat_const 4)
  have c1 : Computable fun q : ℕ × ℕ => homogeneousConstantC1FromWeighted (weightedConstantC1FromBound B) q.1 q.2 :=
    computable_nat_add (computable_nat_add (modelInst.comp computable_aux_prime_bound) (computable_nat_const 1)) (computable_nat_mul (computable_nat_mul (computable_nat_const 4) (computable_nat_add Computable.fst (computable_nat_const 1)))
      (computable_nat_add Computable.snd (computable_nat_const 1)))
  exact ⟨_, _, c0, c1, fun d n hd hn => h d n hd hn⟩

theorem six_sub_twice_cubic_approx_exponent (β : ℝ) : 6 - 2 * cubicApproximationExponent β = 6 - Real.sqrt 30 - β := by
  unfold cubicApproximationExponent
  have h : Real.sqrt 30 = 2 * Real.sqrt (15 / 2) := by
    rw [show (30 : ℝ) = 2 ^ 2 * (15 / 2) by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  linarith

theorem covariant_bound_with_of_gap_bound_with {β sizeFn : ℝ} (hX : MordellDifferenceBound β sizeFn) : CubicSyzygyValueBound β sizeFn := by
  intro c x y hD hF hCond
  have hs := binaryCubic_covariant_syzygy c x y
  have hDiscrNe : 4 * binaryCubicHessian c x y ^ 3 ≠ binaryCubicCovariant c x y ^ 2 := by
    intro he
    have h0 : 27 * binaryCubicDiscriminant c * binaryCubic c x y ^ 2 = 0 := by rw [← hs, he]; ring
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · norm_num at h2
      · exact hD h2
    · exact hF (pow_eq_zero_iff (by norm_num) |>.1 h1)
  have key := (hX (binaryCubicHessian c x y) (binaryCubicCovariant c x y)).2 hDiscrNe hCond
  have e2 : ((4 * binaryCubicHessian c x y ^ 3 - binaryCubicCovariant c x y ^ 2 : ℤ) : ℝ) = 27 * (binaryCubicDiscriminant c : ℝ) * (binaryCubic c x y : ℝ) ^ 2 := by
    rw [hs]; push_cast; ring
  rw [six_sub_twice_cubic_approx_exponent]
  refine lt_of_lt_of_eq key ?_
  rw [e2, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (binaryCubic c x y : ℝ)), abs_of_pos (by norm_num : (0 : ℝ) < 27)]

theorem cubic_covariant_bound_of_cube_square_gap (h : EffectiveMordellDifferenceBound) : EffectiveCubicSyzygyValueBound :=
  fun β hβ hβ' => (h β hβ hβ').imp fun _ hX => covariant_bound_with_of_gap_bound_with hX

theorem counting_and_threshold_of_gap_seq {sizeFn : ℕ → ℕ} (hH : MordellDifferenceBoundWithThresholds sizeFn) (hDerivInput2 : CubicSyzygyImpliesRootApproximation) : CubicBoundsWithThresholds sizeFn ∧ CubicRootApproximationMahlerWithThresholds sizeFn := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · have hf := covariant_bound_with_of_gap_bound_with (hH n hn)
    exact ⟨hf, (hDerivInput2 _ _ (by positivity) hn hf).1⟩
  · exact (hDerivInput2 _ _ (by positivity) hn (covariant_bound_with_of_gap_bound_with (hH n hn))).2

theorem cubic_root_and_threshold_of_covariant (h : EffectiveCubicSyzygyValueBound) (hDerivInput2 : CubicSyzygyImpliesRootApproximation) : EffectiveCubicRootApproximation ∧ EffectiveCubicRootApproximationMahler :=
  ⟨fun β hβ hβ' => (h β hβ hβ').imp fun sizeFn hX => (hDerivInput2 β sizeFn hβ hβ' hX).1,
   fun β hβ hβ' => (h β hβ hβ').imp fun sizeFn hX => (hDerivInput2 β sizeFn hβ hβ' hX).2⟩

end ArithmeticCore.Roth2
