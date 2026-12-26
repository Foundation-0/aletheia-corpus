/- Reading edition
Assembles the preliminary independence and prime estimates into approximation at every
level and establishes numerical bounds for converting those approximations into lift
families.
-/

import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2
import P.Arithmetic.P.PreliminaryLevelApproximationInvariants
import P.Arithmetic.T.TowerConstantsAndLevelRealizations
import P.Arithmetic.S.ScaleLiftMonotonicityAndPrimeSystems
import P.Arithmetic.L.LimitEstimatesAndPrimeSelection
import P.Arithmetic.P.PrimeAndScaleParameterBounds
import P.Arithmetic.L.LevelStepThreePointSplitting
import P.Arithmetic.N.NextLevelFunctionConstruction
import P.Arithmetic.P.ProjectedCutAndDigitTransformBounds
import P.Arithmetic.I.IteratedDigitBoundsAndShiftModels
import P.Arithmetic.B.BoxAverageViaChainTransfers
import P.Arithmetic.M.ModularLiftApproximationAndSplits
import P.Arithmetic.C.CoordinateAndShearedChainTransfer
import P.Arithmetic.C.ChainBoundsAndRationalApproximation
import P.Arithmetic.A.ApproximateFixedPointByBoundedIteration
import P.Arithmetic.E.EnergyStepAssemblyWithNumericBounds
import P.Arithmetic.A.AdjacentModelCombinationAtSix
import P.Arithmetic.I.InitialColumnAndDiagonalApproximation
import P.Arithmetic.S.SuccessorColumnFromProjectedCutsPart2
import P.Arithmetic.W.WeightedInterpolationAndWitnessLifts
import P.Arithmetic.L.LineFamiliesAndDoublingParameters
import P.Arithmetic.T.TwoNodeIdentitiesAndHarmonicAverages
import P.Arithmetic.C.CombinationReductionDistanceBound
import P.Arithmetic.W.WeightedModelsAndRadiusDoubling
import P.Arithmetic.I.InitialAndAllLevelApproximations

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Lifting6
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels
open ArithmeticCore.Scale3 (logT tOfScale etaOfScale invLogPow residueRatio eventually_scale_iff le_T_of_le_million)
open ArithmeticCore.E.Admissible9 (hasLevelRealization)

namespace DescentSizes

theorem log_power_bound_of_le {J t : ℝ} {n k : ℕ} (hIndexJ : 1 ≤ J) (hk : k ≤ n)
    (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hIndexJ]) hk)
      (by norm_num)).trans h

theorem sqrt_le_self_of_one_le {t : ℝ} (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem combined_error_le_geometric {t X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * inductionError t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * inductionError t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold inductionError; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem mul_pow_le_pow_of_sqrt_bound {t X l : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_le_self_of_one_le ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

end DescentSizes

open DescentSizes in
theorem lift_family_of_all_levels_with_aux (sizes : allLevelsApproximation) {A : ArithmeticModel} (d : DegreeTheory A) (h : d.DegreeEstimates 2000)
    (n : ℕ) (J t : ℝ)
    {Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), CombinationSystem (p := p) (A.res p) n η Λ → Prop}
    (spanningFamily : ∀ (p : Nat.Primes) (η : ℝ) (Λ : Finset ℝ), 0 < η → η < 1 / 4 →
        (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (p : ℕ)) →
      (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l') → 7 ≤ (p : ℕ) →
      ∃ 𝒥 : CombinationSystem (p := p) (A.res p) n η Λ, (𝒥.SatisfiesFiberIdentity ∧ Q p n η Λ 𝒥) ∧ ∀ l : Λ, ∃ S :
          TowerTransport (p := p) (A.res p) n l η,
        Admissible9.hasLevelRealization S ∧ ∀ (j : Fin n) E, Uniform2 E →
          𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
              S.pushforward (S.T.G (j + 1) E))
    (hn : 0 < n) (hT : 10 ^ 6 * ((hWMeasurable 2000 n : ℝ) + 1) ^ 3 ≤ t) (hIndexJ : t ^ (levelParameter2 n * 530) ≤ J)
    (hLogPowLeSqrt : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
        Scale3.hasPrimeCombinationLifts d Q n 10 2 (levelParameter2 n) (levelParameter2 n * 530) J t := by
  have hb : 1 ≤ levelParameter2 n ∧ (12 * 6 + 12) * (n + 1) + 9 ≤ levelParameter2 n - 1 ∧
      hWMeasurable 2000 n + 4 ≤ levelParameter2 n - 1 ∧ 10 * ((n + 4) * 10 + 21) ≤ levelParameter2 n * 530 := by
    unfold levelParameter2; omega
  have m₁ : n ≤ hWMeasurable 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have m₂ : 2000 ≤ hWMeasurable 2000 n := le_max_right _ _
  have m₃ : 10 ≤ hWMeasurable 2000 n := le_trans (le_max_right n 10) (le_max_left _ _)
  let K : logT := ⟨hWMeasurable 2000 n, levelParameter2 n - 1, 530, t, hb.2.2.1, le_rfl⟩
  have : Scale3.Control (n : ℝ) := ⟨Nat.cast_le.2 m₁⟩
  have : Scale3.Control ((10 : ℕ) : ℝ) := ⟨Nat.cast_le.2 m₃⟩
  have : Scale3.Control (2000 : ℝ) := ⟨by exact_mod_cast m₂⟩
  have all := eventually_scale_iff.1 ((ArithmeticCore.Scale3.eventually_size_and_log_bounds n (C₀ := 10) (by omega)).and
      (ArithmeticCore.Scale3.eventually_scale_pos.and
    (ArithmeticCore.Scale3.eventually_mul_lambda_pow_le_J 2 1 (le_T_of_le_million (by norm_num)) (ArithmeticCore.Scale3.affineLineGrading (by intro _ _; omega)))))
  have hSevenLeT : (7 : ℝ) ≤ t := (le_T_of_le_million (by norm_num)).trans hT
  have ht : (3 : ℝ) ≤ t := by linarith
  have hSevenLeJ : (7 : ℝ) ≤ J :=
    hSevenLeT.trans ((le_self_pow₀ (by linarith) (Nat.mul_ne_zero (by omega) (by omega))).trans hIndexJ)
  have hLogJLeT : Real.log J ≤ t := by
    have := log_power_bound_of_le (k := 1) (by linarith) hn hLogPowLeSqrt
    linarith [sqrt_le_self_of_one_le (show 1 ≤ t by linarith), Real.log_nonneg (show 1 ≤ J by linarith)]
  have ok : ∀ l : ℝ, t ^ levelParameter2 n / 2 ≤ l → l ≤ t ^ levelParameter2 n → logT.withinBounds ⟨J, l⟩ :=
      fun l hl hl' => by
    have hPowLeL : t ^ (levelParameter2 n - 1) ≤ l :=
      calc t ^ (levelParameter2 n - 1) = t ^ (levelParameter2 n - 1) * 2 / 2 := by ring
        _ ≤ t ^ (levelParameter2 n - 1) * t / 2 := by gcongr; linarith
        _ = t ^ levelParameter2 n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb.1]
        _ ≤ l := hl
    refine ⟨hT, hPowLeL, ?_, hLogJLeT⟩
    calc l ^ 530 ≤ (t ^ levelParameter2 n) ^ 530 :=
          pow_le_pow_left₀ (le_trans (by positivity) hPowLeL) hl' 530
      _ ≤ J := by rwa [← pow_mul]
  have H := fun l hl hl' => all ⟨J, l⟩ (ok l hl hl')
  have e_t : ∀ s : Sc, tOfScale s = t := fun _ => rfl
  intro Λ hΛ hd
  have hη : (0 : ℝ) < t⁻¹ ^ 2 := by positivity
  have hInvSqLt : t⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ 10 := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ 10 ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ 10) =>
    spanningFamily p _ Λ hη hInvSqLt (fun l hl => by
      obtain ⟨-, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hSevenLeJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hL hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL2 => ?_⟩
  have hokL := ok l (hΛ l l.2).1 (hΛ l l.2).2
  obtain ⟨⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.logSizeBound ⟨J, l⟩ n 10 ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * 10 + 21) : ℕ) : ℝ) ≤ (levelParameter2 n * 530 : ℕ) := by
      exact_mod_cast hb.2.2.2
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ t by linarith)
    simp only [e_t] at hD
    push_cast at h2 hD ⊢
    linarith
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have hdj := log_power_bound_of_le (k := (j : ℕ) + 1) (by linarith) hj hLogPowLeSqrt
  have adm : Admissible9.ScaleAssumptions n 6 (⟨J, l⟩ : Sc) := ⟨hn, by norm_num, hb.2.1, hokL⟩
  obtain ⟨y, hy, hl⟩ := sizes (K := K) (d := d) (C := 2000) (s := ⟨J, l⟩)
      (fun p => S p.1 p.2.1 p.2.2 l) h adm
    (fun p => hL p.1 p.2.1 p.2.2 l) hLogPowLeSqrt ((j : ℕ) + 1) hj z hz₀ hz' L hL2
  have hMonoLe := combined_error_le_geometric (show 1 ≤ t by linarith) hdj
  obtain ⟨badLocus, hBadCard, hGood⟩ := hl.mono (largerSigma := invLogPow ⟨J, l⟩ 5) (e' := invLogPow ⟨J, l⟩ 5) hMonoLe hMonoLe
  refine ⟨y, badLocus, hy.fin, hy.mean, hy.range.2 _ (by simp [e_t]), ?_, hy.ht.trans ?_, hBadCard, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [e_t]))
  · have h1 := mul_pow_le_pow_of_sqrt_bound (b := levelParameter2 n) (show 1 ≤ t by linarith) hdj
        (by linarith [k₁.trans k₂])
      (hΛ l l.2).2 hb.1
    simp only [ArithmeticCore.Scale3.residueRatio, ArithmeticCore.Scale3.etaOfScale, e_t]
    push_cast at h1 ⊢
    linarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hDependsOn : DependsOn (fun ω => E ω ≠ project2 _ L ω) (I : Set CoordSlot) := fun ω ω' hω => by
      simp only [project2, dependsOn_iff_kerOn.2 hI hω, dependsOn_iff_kerOn.2 hI' hω]
    have := hGood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_local hDependsOn).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ t⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [ArithmeticCore.Scale3.invLogPow, e_t]; linarith)

end ArithmeticCore.E.Lifting6

end

end

namespace ArithmeticCore.E.Lifting6

open ArithmeticCore.E.Admissible9

theorem all_levels_approximation : allLevelsApproximation := by
  have hBase : IndependentSumSplit := split_independent_sum
  have hExtend : IndependentExtension := extend_independence
  have hPrimeBounds : PrimeParameterBounds := prime_parameter_bounds
  have hScaleBounds : ScaleBounds := scale_bounds
  have hInst : PreTransformBounds := pre_bounds_of_addition pre_addition
  have hBoxAvg : BoxAverageEstimate := box_average_estimate
      (coordinate_average hBase extract_constant_term line_average_distance) shifted_box_estimate
  have hBoxConsequence : EnergyStep := energy_step choose_samples hPrimeBounds hScaleBounds hBoxAvg
  have hScaleAux : ApproximateFixedPoint := find_approximate_fixed_point hPrimeBounds hScaleBounds initialize_box hBoxConsequence
  have hExtensionAux : RationalApproximation := rational_approximation hPrimeBounds hScaleBounds hExtend (evaluate_independent_input hExtend)
  have hApproxAux : InitialColumn := initial_column hPrimeBounds hScaleBounds hScaleAux
      (initial_box_comparison hBase) choose_model hExtensionAux
    compare_model_to_reference compare_approximation_to_model diagonal_identity
  have hPreTransformAux : IteratedPreEstimate :=
    iterate_pre single_pre_step hInst (preserve_relation_under_pre pre_addition hInst) commute_pre_and_scaling
  have hPrimeApproxAux : SuccessorColumn := successor_column hPrimeBounds hScaleBounds
      (combine_adjacent_models hPrimeBounds hScaleBounds hExtend preserve_distance_under_projection) hExtensionAux
    choose_fourth_term control_fourth_term choose_intermediate_model hPreTransformAux transfer_model_error
        (scaled_model_estimates hExtend) choose_model compare_approximation_to_model compare_scaled_model
  have hInst2 : DiagonalApproximation := approximation_on_diagonal hPrimeBounds hScaleBounds compare_scales
  exact @all_levels_of_induction_estimates hPrimeBounds hApproxAux hPrimeApproxAux hInst2 half_scale_distance choose_test_family tail_distance level_induction_of_width_params adjacent_level_order
      line_norm_bounds parameters_at_each_prime
    approximate_weighted_points reduction_distance control_sum_defect two_point_identities normalized_average_distance approximate_weighted_sum approximate_fibre
        extend_to_larger_size small_size_lifts
    induct_on_size

end ArithmeticCore.E.Lifting6
