/- Reading edition
Combines three families of parameter estimates with the volume and two further auxiliary
bounds to establish the required estimate for their combined constant.
-/

import P.ExplicitBounds.A.ArithmeticEvaluationAndHeightBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2
open _root_.NumberField ArithmeticCore MvPolynomial WeightBudget SubspaceTheorem2.WeightBudget

theorem assemble_auxiliary_estimate2 : ArithmeticDataAssembly := by
  intro cI cN cP hInfLemma hFinLemma hPairing hPairingBound hPairingAux hIndexBound N q d t u hN F _ _ hd B hB T fI fF y hli c a
      J hc1 hcLower4
    hAction4 hUpperBound hLogTBound hValEq hinf hfin hvol hIndexJ hCLogT ξ hξ hXiYRel hXiYProp
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixFamilyHouse B) := Real.log_nonneg (one_le_matrix_house B)
  have hOneLeLogB : 1 ≤ matrixDiscriminantHeight B := by unfold matrixDiscriminantHeight; linarith
  have hLogBLeSubOne : Real.log (matrixFamilyHouse B) ≤ matrixDiscriminantHeight B - 1 := by unfold matrixDiscriminantHeight; linarith
  have hY : cI N q d t u + cN N q d t u + cP N q d t u + 1 ≤ combinedHeightThreshold cI cN cP N q d t u := by
    unfold combinedHeightThreshold; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hFourLeConst : 4 ≤ combinedHeightThreshold cI cN cP N q d t u := by
    unfold combinedHeightThreshold
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ combinedHeightThreshold cI cN cP N q d t u → (k : ℝ) * matrixDiscriminantHeight B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) hIndexJ
  have hFourLeJ : 4 ≤ J := by
    have hFourLeConstReal : (4 : ℝ) ≤ combinedHeightThreshold cI cN cP N q d t u := by exact_mod_cast hFourLeConst
    nlinarith
  have hJNonneg : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := hInfLemma N q d t u hN F hd B hB fI y hli c J hc1 hcLower4 hinf
      (hcF _ (by omega))
  obtain ⟨finWitness, y', A, M, hF⟩ :=
    hFinLemma N q d t u hN F hd B hB T fF y hli a J hAction4 hUpperBound hLogTBound hValEq hfin hI.hYHeight
        (hcF _ (by omega)) hCLogT
  obtain ⟨j₁, j₂, hjNe, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    hPairing N q d t u hN F hd B y hli J hI.hYHeight (hcF _ (by omega)) ξ hξ hXiYRel hXiYProp
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hDenomPos : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have hhNonneg : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hDenomPos.le hneg.le
    linarith [hP.h_pos]
  have hLogHeightMLe : ArithmeticCore.integerLogHeight M ≤ J := hF.hMHeight2.trans (hcF _ (by omega))
  have hLogHeightMZeroLe : ArithmeticCore.integerLogHeight M₀ ≤ J := hP.mZeroHeightLe.trans (hcF _ (by omega))
  have hsize := arithmetic_assignment_log_house_le hN hOneLeD hJNonneg hI hF hP
  refine ⟨arithmeticAssignment (t := t) B (indexedPlaceChoice num fI) y ε θ finWitness y' A a' cc gg s₀ t₀,
      indexedPlaceChoice num fI, M, M₀, hjNe, j₁, j₂,
    indexedPlaceWeight num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      hbHeight := indexed_place_weight_bounds num hc1 hcLower4
      hb := hhNonneg
      hShiftLe3 := hP.hShiftLe3
      hIndexNe4 := hP.hIndexNe4
      sum_product_of_injective_placement := ?_
      ne := ?_
      small := ?_ }
  · exact arithmetic_assignment_satisfies_rel (t := t) B (indexedPlaceChoice num fI) y ε θ finWitness y' A a' cc gg s₀ t₀ M M₀ hjNe
        j₁ j₂ hF.hScaledEq3 hF.sumProdEqPower
      hP.hFirstEq3 hP.hCombEq hP.bezoutIdentity
  · intro x m
    refine log_house_le_of_house_le_exp _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (house_coeff_le_coeffHouseSum _ m).trans ((relation_coeff_house_sum_le hN B
        (indexedPlaceChoice num fI) M M₀ hjNe hP.hShiftLe3 j₁ j₂ x).trans
      ((twice_relation_house_bound_le_exp (by omega) B M M₀).trans (Real.exp_le_exp.2
        (relation_log_bound_le_threshold cI cN cP (by omega) hOneLeLogB hLogBLeSubOne hF.hMHeight2 hP.mZeroHeightLe))))
  · exact variable_weight_le_budget hN hOneLeD (indexed_place_weight_bounds num hc1 hcLower4) hhNonneg hP.h_le
  · have hMulJLe : ∀ n : ℕ, n ≤ complexityBound N q d t u → (n : ℝ) * J ≤ complexityBound N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hJNonneg
    obtain ⟨hNB, -, hConstBound, -, -, hwB, hConstScale⟩ := weight_budget_base_bounds N q d t u
    have hdConstLe : d * defaultVariableWeight N q d t ≤ complexityBound N q d t u := by
      have := twenty_base_pow_four_le_budget N q d t u
      have h2 : d * defaultVariableWeight N q d t ≤ weightBudgetBase N q d t u * weightBudgetBase N q d t u :=
          Nat.mul_le_mul hConstBound hwB
      have h3 : weightBudgetBase N q d t u * weightBudgetBase N q d t u ≤ weightBudgetBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have hTwoDNLe : 2 * d * N ≤ complexityBound N q d t u := by
      have := twenty_base_pow_four_le_budget N q d t u
      have h2 : d * N ≤ weightBudgetBase N q d t u * weightBudgetBase N q d t u := Nat.mul_le_mul hConstBound hNB
      have h3 : weightBudgetBase N q d t u * weightBudgetBase N q d t u ≤ weightBudgetBase N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : arithmeticAssignment (t := t) B (indexedPlaceChoice num fI) y ε θ finWitness y' A a' cc gg s₀ t₀
          (distinguishedVariable 0) =
          (∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t := rfl
      rw [hz]
      have hφ : HeightElimination.logHouse ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t) ≤
          (defaultVariableWeight N q d t : ℝ) * J :=
        hsize (PresentationVariable.squareInterp)
      have hNormProdNeZero : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) ≠ 0 :=
          Algebra.norm_ne_zero_iff.2 hI.hPowNeZero
      have hu0 : ∀ g, Algebra.norm ℤ (finWitness g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.uNeZero g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (finWitness g) : ℤ) : ℝ) ^ complementProductExponent N q t := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) : ℝ)| +
          ∑ g, (complementProductExponent N q t : ℝ) * Real.log |(Algebra.norm ℤ (finWitness g) : ℝ)| ≤
          ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t)) := by
        refine le_trans (le_of_eq ?_) (log_abs_le_integer_log_height _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast hNormProdNeZero)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, hPairingBound N q d t u _ _ _ _ _ J hN hOneLeD (by linarith) hvol hI.coefficientBound3
          hF.auxiliary_structure_of_components hsum⟩
      calc ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t))
          ≤ d * HeightElimination.logHouse ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ * ∏ g, finWitness g ^ complementProductExponent N q t) :=
              (hIndexBound d F hd _).1
        _ ≤ d * ((defaultVariableWeight N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * defaultVariableWeight N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hdConstLe
    | succ j =>
      have hz : arithmeticAssignment (t := t) B (indexedPlaceChoice num fI) y ε θ finWitness y' A a' cc gg s₀ t₀
          (distinguishedVariable (j + 1)) = cc := rfl
      rw [hz]
      have hNormCcNeZero : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.ccNeZero
      refine ⟨?_, hPairingAux N q d t u h' _ J hN hOneLeD (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_le_integer_log_height _)) (j + 1) (by omega) hj⟩
      have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg
      calc ArithmeticCore.integerLogHeight (Algebra.norm ℤ cc) ≤ d * HeightElimination.logHouse cc := (hIndexBound d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := hMulJLe _ hTwoDNLe
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.hMNeZero)
        hP.hM0NeZero) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.hPowNeZero
    · exact Algebra.norm_ne_zero_iff.2 hP.hgNeZero2
    · exact Algebra.norm_ne_zero_iff.2 hP.ccNeZero
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (hB f)
  · show ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ
        cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ complexityBound N q d t u * J
    have h1 := SubspaceTheorem2.WeightBudget.integer_log_height_mul_le2
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := SubspaceTheorem2.WeightBudget.integer_log_height_mul_le2
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := SubspaceTheorem2.WeightBudget.integer_log_height_mul_le2
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := SubspaceTheorem2.WeightBudget.integer_log_height_mul_le2
        (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := SubspaceTheorem2.WeightBudget.integer_log_height_mul_le2 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ))
        (Algebra.norm ℤ gg)
    have hDetNormBound := SubspaceTheorem2.WeightBudget.integer_log_height_prod_le_sum Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hdOne : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeD
    obtain ⟨-, -, t2⟩ := half_reciprocal_exponent_bounds N q d t
    have hHeightNormProdLe : ArithmeticCore.integerLogHeight (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ weightDenominator N q d t * θ)) ≤
        d * ((2 * importedKappa11 N q d t * weightDenominator N q d t + 1 + 2 * importedKappa11 N q d t) * J) := by
      refine (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.scaledThetaHeightLe.trans ?_) hdNonneg)
      refine mul_le_mul_of_nonneg_right ?_ hJNonneg
      nlinarith
    have hHeightNormGgLe : ArithmeticCore.integerLogHeight (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.hgHeight hdNonneg)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hHeightNormCcLe : ArithmeticCore.integerLogHeight (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.ccHeightLe.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) hJNonneg)) hdNonneg)
    have hLogBLeJ : Real.log (matrixFamilyHouse B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have hSumHeightDetLe : ∑ f, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, ArithmeticCore.integerLogHeight (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (hIndexBound d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((log_house_det_le B f).trans (by
                have := mul_le_mul_of_nonneg_left hLogBLeJ (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) hdNonneg)
        _ = _ := by simp
    have hCoeffSumLe : (d : ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + 1 + 2 * importedKappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ complexityBound N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (aggregate_exponent_le_budget N q d t u)
      have e : ((d * (2 * importedKappa11 N q d t * weightDenominator N q d t + 1 + 2 * importedKappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d :
              ℝ) * (2 * importedKappa11 N q d t * weightDenominator N q d t + 1 + 2 * importedKappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right hCoeffSumLe hJNonneg
    linarith only [h1, h2, h3, h4, h5, hDetNormBound, hHeightNormProdLe, hHeightNormGgLe, hHeightNormCcLe,
        hSumHeightDetLe, hLogHeightMLe, hLogHeightMZeroLe, e1, e2]

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
