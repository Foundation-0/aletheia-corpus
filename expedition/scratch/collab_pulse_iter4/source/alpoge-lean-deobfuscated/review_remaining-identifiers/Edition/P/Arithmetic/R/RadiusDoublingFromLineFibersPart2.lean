/- Reading edition
Uses line fiber approximations to extend adjacent-level approximations to a larger radius
while controlling the additional error and degree.
-/

import P.Arithmetic.A.AllLevelsApproximationAssembly
import P.PrimeCoordinates.S.ScaleLevelStepDescent

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.LevelStepLifting MetricCone
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow residueRatio)

private theorem inv_pow_six_le_induction_error {t : ℝ} (ht : 1 ≤ t) : t⁻¹ ^ 6 ≤ inductionError t := by
  have h₀ : 0 < t := by linarith
  have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨h₀.le, by nlinarith⟩
  have hs₀ : 0 < √t := Real.sqrt_pos.2 h₀
  rw [inductionError, pow_succ, div_eq_mul_inv]
  gcongr

private theorem induction_error_le_inv_pow_five {t : ℝ} (ht : 1 ≤ t) : inductionError t ≤ t⁻¹ ^ 5 :=
  div_le_self (by positivity) (Real.one_le_sqrt.2 ht)

theorem extend_to_larger_size : doublingOfFiberApprox := by
  intro fibre K A d C n j s _ _ _ 𝒮 z ε₁ ε₂ D₁ D₂ hA wide hFAux hj hz hzJ hε₁ hε₂ hDBound hNondeg h₁ h₂
  have ok := wide.ok
  have hWideExponent := wide.exponent
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  obtain ⟨c₂, rfl, hEven3⟩ := ArithmeticCore.Scales.level_step_approximable_of_local_bounds (n :=
      n) hA h₀ 4 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  have ev : ∀ {P : Sc → Prop}, (∀ᶠ s in ArithmeticCore.Scales.scaleFilter, P s) → P s := fun h =>
      ArithmeticCore.Scales.eventually_scale_iff.1 h s ok
  have hEven3 := ev hEven3
  have hApproxAtN := ev (ArithmeticCore.Scales.eventually_split_scale_coords n (C₀ := 10) (by omega))
  have hloc := ev (ArithmeticCore.Scales.exists_pair_approx_linear_combination n h₀ 1
      (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)))
  have hApproxAuxAtN := ev (ArithmeticCore.Scales.eventually_box_law_size_params n (C₀ := 10) (by omega))
  obtain ⟨hΔ, -⟩ := ev (ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := 10) (by omega))
  obtain ⟨-, hApproxRight⟩ := ev ArithmeticCore.Scales.eventually_scaled_variance_bounds
  have hti := ev (ArithmeticCore.Scales.eventually_invLambda_le_invLogPow 8 6 (ArithmeticCore.Scales.le_T_of_le_million
      (by norm_num)) (by omega))
  obtain ⟨-, -, pos, -⟩ := ev ArithmeticCore.Scales.eventually_invPowers_pos_antitone
  have hκ := ev (ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 2 7 (ArithmeticCore.Scales.le_T_of_le_million
      (by norm_num)) (by omega))
  have hApproxTwoOne := ev (ArithmeticCore.Scales.eventually_mul_lambda_pow_le_J 2 1
      (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading
      (by intro _ _; omega)))
  obtain ⟨ht, hTLeLam, hLamLeJ⟩ := ev ArithmeticCore.Scales.eventually_scale_pos
  have hSixteenLeT := ev (ArithmeticCore.Scales.eventually_le_log 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)))
  have h21 : s.lam ^ 21 ≤ s.J := ok.lam_pow_le_J (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  have hSixteenLeJ : 16 ≤ s.J := hSixteenLeT.trans (hTLeLam.trans hLamLeJ)
  obtain ⟨hQ, -, hQAux⟩ := floor_exp_half_log_bounds (show 0 ≤ z by linarith)
  have m₁ : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have m₀ : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have one : (fun p => (𝒮 p).T.interpolated j 1) = fun p => (𝒮 p).T.G (j + 1) := funext fun p => levelStep_one _ j
  have zero : ∀ p, (𝒮 p).T.interpolated j 0 = (𝒮 p).T.G j := fun p => by funext E; simp [TowerConstants2.interpolated, geodesicPoint]
  set k := ceilSeventhPower (tOfScale s) + 2 with hk
  have hShiftedEstimate := centeredCoord_nearly_uniform (J := s.J) (z := z / 2 + s.logSizeBound n 10) (by linarith) (by linarith) 0
  have sY := centeredCoord_nearly_uniform (J := s.J) (z := z - Real.log (halfExpFloor z)) (by linarith) (by linarith) 1
  obtain ⟨hSupport, hg, hSupportAux⟩ := hApproxAtN z 0 1 hz fun h => zero_ne_one (congrArg Prod.snd h)
  have hKLeLam : (k : ℝ) ≤ s.lam := by
    have := Nat.ceil_lt_add_one (show 0 ≤ tOfScale s ^ 7 by positivity)
    have h7 : (1 : ℝ) ≤ tOfScale s ^ 7 := one_le_pow₀ (by linarith)
    simp only [hk, ceilSeventhPower, Nat.cast_add, Nat.cast_ofNat]
    linarith
  choose g hg using fun v : Fin k => hg (negatedNodeIndex k v) (by
    simpa [negatedNodeIndex] using (Nat.cast_le.2 v.2.le).trans hKLeLam)
  choose E' hSupportAux using hSupportAux
  choose E₁ E₂ exists_uniform_multiplier_of_lifts controlled_approx_of_same_point hu using fun p =>
      hloc p (𝒮 p).W ((𝒮 p).T.interpolated j 1) ((𝒮 p).T.G j) _ _
    (halfExpFloor z) (E' p) (levelStep_symmetric _ hj m₁) (zero p ▸ levelStep_symmetric _ hj m₀)
        (levelStep_le_partitionElement _ hj m₁) (zero p ▸ levelStep_le_partitionElement _ hj m₀)
        hShiftedEstimate.isLocal sY.isLocal
    (hApproxAuxAtN z _ (by linarith) hSupport) (hSupportAux p).1 (hSupportAux p).2.1 (hSupportAux p).2.2
  obtain ⟨y₁, r₁, l₁⟩ := h₁ _ hShiftedEstimate
  obtain ⟨y₂, r₂, l₂⟩ := h₂ _ sY
  let U : ArithmeticCore.Scales.FinitePlace2 d 𝒮 j k 1 ε₁ ε₂ D₁ D₂ := ⟨_, _,
      hShiftedEstimate.isLocal, sY.isLocal, y₁, y₂, r₁, r₂,
      one ▸ l₁, l₂, g, E₁, E₂,
    exists_uniform_multiplier_of_lifts, fun p v => line_pair_approx_of_rename_error (by linarith)
        (exists_uniform_multiplier_of_lifts p) (controlled_approx_of_same_point p) (hg v)⟩
  obtain ⟨w, hFibre, hFibreAux⟩ := fibre (Q := halfExpFloor z) U hA wide hFAux hj hQ (by linarith) hε₁ hε₂ hDBound hNondeg
  have t1 : 1 ≤ tOfScale s := by linarith
  have hFirstAtT := inv_pow_six_le_induction_error t1
  have hSecondAtT := induction_error_le_inv_pow_five t1
  have hInvEncodingPowBound : (tOfScale s)⁻¹ ^ 5 ≤ 1 / 16 := by
    have : (tOfScale s)⁻¹ ≤ 16⁻¹ := by gcongr
    calc (tOfScale s)⁻¹ ^ 5 ≤ (tOfScale s)⁻¹ :=
        pow_le_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 16 := by linarith
  have hEightMulLeErrorRate : 8 * s.invLambdaPow 1 ≤ inductionError (tOfScale s) := hti.trans hFirstAtT
  have hLogFloorProductBound : residueRatio s * Real.log (halfExpFloor z) ≤ s.lam * s.J :=
    mul_le_mul hApproxRight (by linarith) (Real.log_natCast_nonneg _) (by linarith)
  have hPosAtOne := pos 1
  have hfin := hEven3 𝒮 j 1 z _ _ (ε₁ + ε₂ + 4 * inductionError (tOfScale s)) _ _ w _ hj m₁
      (by linarith) hSupport hFibre ?_ hFibreAux hu
    (by linarith) (by linarith) ?_
  · rw [one] at hfin
    refine ArithmeticCore.Scales.approximable_mono hfin le_rfl ?_
    have := add_powers_le_power_sum_succ (show 2 ≤ s.lam by linarith) 21 (30 * 4 + 77)
    norm_num at this ⊢
    linarith
  · have h₄ : 2 * s.lam ≤ s.J := by simpa using hApproxTwoOne
    have h₅ : s.lam * s.J ≤ s.J ^ 2 / 2 := by nlinarith
    have h₆ : s.J ≤ s.J ^ 2 / 2 := by nlinarith
    linarith
  · have : invLogPow s 5 = (tOfScale s)⁻¹ ^ 5 := rfl
    linarith

end ArithmeticCore.E.PrimeLifting
