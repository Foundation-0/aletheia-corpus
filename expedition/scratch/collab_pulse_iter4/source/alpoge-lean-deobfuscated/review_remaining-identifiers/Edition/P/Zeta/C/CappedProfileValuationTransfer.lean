/- Reading edition
Transfers valuation domination to pointwise capped profiles by changing moduli, reducing
the upper endpoint by 10 log T and adding a fourth level error.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.M.ModulusChangeForCappedStacks
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.N.NestedModulusComparison
public import P.Zeta.S.StackedFamilyErrorBounds
public import P.Zeta.S.StackedEnergyEstimates
public import P.Zeta.M.ModulusChangeCarryEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_scaled_moduli_with_log_bound {T : ℝ} (hT : 1 ≤ T) (Q : σ → ℕ) [∀ α, NeZero (Q α)] (k : ℕ) :
    ∃ Q' : σ → ℕ, (∀ α, NeZero (Q' α)) ∧ (∀ α, (Q α : ℝ) * T ^ k ≤ Q' α) ∧
      ∀ α, Real.log (Q' α) ≤ Real.log (Q α) + k * Real.log T + 1 := by
  have h1 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  refine ⟨fun α => ⌈(Q α : ℝ) * T ^ k⌉₊, fun α => ⟨?_⟩, fun α =>
    (ZetaTheory.StackedEnergy.ceil_mul_pow_bounds (h1 α) hT k).1, fun α =>
    (ZetaTheory.StackedEnergy.ceil_mul_pow_bounds (h1 α) hT k).2⟩
  have := (ZetaTheory.StackedEnergy.ceil_mul_pow_bounds (h1 α) hT k).1
  have hp : (0 : ℝ) < ⌈(Q α : ℝ) * T ^ k⌉₊ :=
    lt_of_lt_of_le (mul_pos (by linarith [h1 α]) (by positivity)) this
  exact_mod_cast hp.ne'

private theorem combined_low_digit_errors_le_four (hT : isAdmissible2 sc) : 3 * lowDigitSum sc 1 + 2 * lowDigitSum sc 3 ≤ lowDigitSum sc 4 := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  unfold lowDigitSum
  have hRpowMono : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have h5 : (5 : ℝ) ≤ sc.T ^ (2 / 81 : ℝ) := by
    have hFiveLe : (5 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ (2 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      calc (5 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
        _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * (2 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact hFiveLe.trans (Real.rpow_le_rpow (by positivity) hT.1 (by norm_num))
  have hsplit : sc.T ^ (-((1 / 3 : ℝ) ^ 4)) = sc.T ^ (2 / 81 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := by
    rw [← Real.rpow_add hTPos4]
    norm_num
  rw [hsplit]
  have hp : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 3)) := Real.rpow_nonneg hTPos4.le _
  nlinarith

theorem dominates_valuation_change_modulus (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {θ : ℝ≥0} (hθ : θ ≤ 1) (hThetaLower7 : (sc.T)⁻¹ ≤ θ)
    (hp : ∀ α m μ, p α m μ ≤ 1) {q' : σ → ℕ} [∀ α, NeZero (q' α)]
    (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hLogQAdd : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (y : StructuralData w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • p α)) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) ∧
        Nonempty (w.VanishingWeights sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => p α m μ - θ))))
    (hcell : ∀ α, ∃ ζ : CellStableFamily w sc (q' α) (fun m μ => p α m μ - θ), CellApproximationBounds ζ)
    (h : UniformStackApproximation sc p y lo U δ) :
    UniformStackApproximation sc (fun α m μ => min (p α m μ) θ) (changeModulus θ q' y) lo (U - 10 * Real.log sc.T)
      (δ + lowDigitSum sc 4) := by
  intro Q _ hQq hQReal hQLog
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hOneLeLogT : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hTPos4]
    have := Real.exp_one_lt_d9
    linarith [sc.hundred_le_T]
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpos : ∀ (X : σ → ℕ) [∀ α, NeZero (X α)] (α : σ), (0 : ℝ) < X α := fun X _ α => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hScaleLe : ∀ (X X' : σ → ℕ) (k : ℕ), (∀ α, (X α : ℝ) * sc.T ^ k ≤ X' α) → ∀ α, (X α : ℝ) ≤ X' α :=
    fun X X' k h α => le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)) (h α)
  obtain ⟨Q₀, hQZeroNeZero, hQZeroLower, hLogQZeroBounds⟩ := exists_scaled_moduli_with_log_bound hOneLeT5 Q 4
  obtain ⟨Q₁, hQOneNeZero, hQOneLower, hLogQOneBounds⟩ := exists_scaled_moduli_with_log_bound hOneLeT5 Q₀ 10
  obtain ⟨Q₂, hQTwoNeZero, hQTwoLower, hLogQTwoBounds⟩ := exists_scaled_moduli_with_log_bound hOneLeT5 Q₁ 10
  have hQLeQZero := hScaleLe _ _ _ hQZeroLower
  have hQZeroLeQOne2 := hScaleLe _ _ _ hQOneLower
  have hQOneLeQTwo2 := hScaleLe _ _ _ hQTwoLower
  have hLogQUpper : ∀ α, Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => (hQReal α).2
  have hLogQZeroLeU : ∀ α, Real.log (Q₀ α) ≤ U := fun α => by
    push_cast at hLogQZeroBounds; linarith [hLogQZeroBounds α, hLogQUpper α]
  have hLogQTwoUpper : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    push_cast at hLogQZeroBounds hLogQOneBounds hLogQTwoBounds; linarith [hLogQZeroBounds α, hLogQOneBounds α, hLogQTwoBounds α, hLogQUpper α]
  have hLogQOneLeShift : ∀ α, Real.log (Q₁ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₁ α) (hQOneLeQTwo2 α)).trans (hLogQTwoUpper α)
  have hLogQZeroLeShift : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (hpos Q₀ α) (hQZeroLeQOne2 α)).trans (hLogQOneLeShift α)
  have hLogQZeroLower : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (hQReal α).1.trans (Real.log_le_log (hpos Q α) (hQLeQZero α))
  have hLoLeLogQOne2 : ∀ α, lo ≤ Real.log (Q₁ α) := fun α =>
    (hLogQZeroLower α).trans (Real.log_le_log (hpos Q₀ α) (hQZeroLeQOne2 α))
  have hLogQTwoLower : ∀ α, lo ≤ Real.log (Q₂ α) := fun α =>
    (hLoLeLogQOne2 α).trans (Real.log_le_log (hpos Q₁ α) (hQOneLeQTwo2 α))
  have hQZeroLarge : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQq α).trans (hQLeQZero α)
  have hQOneLarge : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₁ α := fun α => (hQZeroLarge α).trans (hQZeroLeQOne2 α)
  have hQTwoLarge : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => (hQOneLarge α).trans (hQOneLeQTwo2 α)
  have hLogQSmall : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQUpper α]
  have hLogQZeroSmall : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQZeroLeShift α]
  have hLogQOneSmall : ∀ α, Real.log (Q₁ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQOneLeShift α]
  have hLogQTwoSmall : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQTwoUpper α]
  have hExists := hex Q hQq (fun α => ⟨(hQReal α).1, by linarith [hLogQUpper α]⟩)
  have E₀ := hex Q₀ hQZeroLarge (fun α => ⟨hLogQZeroLower α, hLogQZeroLeShift α⟩)
  have E₁ := hex Q₁ hQOneLarge (fun α => ⟨hLoLeLogQOne2 α, hLogQOneLeShift α⟩)
  have E₂ := hex Q₂ hQTwoLarge (fun α => ⟨hLogQTwoLower α, hLogQTwoUpper α⟩)
  let vanishingWeights2 : ∀ α, w.VanishingWeights sc (Q₀ α) (p α) := fun α => Classical.choice (E₀ α).1
  let minVanishingWeights : ∀ α, w.VanishingWeights sc (Q₀ α) (fun m μ => min (p α m μ) θ) := fun α => Classical.choice (E₀ α).2.1
  choose ζ hζ using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (vanishingWeights2 α)
  choose hLower7 hLowerApprox2 using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (minVanishingWeights α)
  choose residualFamily hResidualFamily using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (Classical.choice (E₀ α).2.2.1)
  choose upperFamily hRangeAux3 using fun α => exists_regular_of_approximant hT (hLogQSmall α) (Classical.choice (hExists α).2.2.1)
  choose hFamilyLeft hFamilyBound4 using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (Classical.choice (E₀ α).2.2.2.1)
  choose hFamilyRight hFamilyBoundAux using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (Classical.choice (E₀ α).2.2.2.2.1)
  choose hFamilyAux3 hFamilyProps using fun α => exists_regular_of_approximant hT (hLogQZeroSmall α) (Classical.choice (E₀ α).2.2.2.2.2)
  have hMain := controlled_approx_change_modulus_stack hThetaLower7 hθ hT hσ ζ hLower7 upperFamily residualFamily (fun α => (hζ α).2) (fun α => (hLowerApprox2 α).2)
    (fun α => (hRangeAux3 α).2) (fun α => (hResidualFamily α).2) hFamilyLeft hFamilyRight hFamilyAux3 (fun α => (hFamilyBound4 α).2) (fun α => (hFamilyBoundAux α).2)
    (fun α => (hFamilyProps α).2) hQZeroLower hQOneLower hLogQOneSmall (fun α => ⟨(E₁ α).1, (E₁ α).2.1, (E₁ α).2.2.1⟩)
    (fun α => ⟨(E₁ α).2.2.2.1, (E₁ α).2.2.2.2.1, (E₁ α).2.2.2.2.2⟩) Q₂ hQTwoLower hLogQTwoSmall (fun α => (E₂ α).2.1)
  have hStackEq : (StructuralData.stack fun α => (ζ α).toStructuralData) = StructuralData.stack fun α => (vanishingWeights2 α).toRationalApproximantFamily.toStructuralData := by
    congr 1; funext α; exact (hζ α).1
  have em : (StructuralData.stack fun α => (hLower7 α).toStructuralData) = StructuralData.stack fun α => (minVanishingWeights α).toRationalApproximantFamily.toStructuralData := by
    congr 1; funext α; exact (hLowerApprox2 α).1
  rw [hStackEq, em] at hMain
  have hST : ∑ α, Real.log (Q₀ α) ≤ sc.T := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogQZeroSmall α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right hσ (Real.rpow_nonneg hTPos4.le _)
      _ = sc.T ^ (1 / 500 : ℝ) := by rw [← Real.rpow_add hTPos4]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hτ1 : 2 * (Fintype.card σ : ℝ) * (sc.T ^ 4)⁻¹ ≤ 1 := by
    have hCardLeT : (Fintype.card σ : ℝ) ≤ sc.T := hσ.trans hTRootLeT
    have hTLeCube : sc.T ≤ sc.T ^ 3 := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ 3 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
    have h4 : 2 * sc.T ≤ sc.T ^ 4 := by
      have : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
      rw [this]; nlinarith [sc.hundred_le_T]
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    linarith
  have hQLarge : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    (hq α).trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)) (hQq α))
  have hqTPowFourLeQ : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (Nat.cast_nonneg _)) (hQq α)
  have hJ₀ := h Q₀ hQZeroLarge (fun α => ⟨hLogQZeroLower α, hLogQZeroLeU α⟩) vanishingWeights2
  have hle := ZetaTheory.ModulusChange2.changeModulus_combined_bound hT hσ hLogQZeroSmall vanishingWeights2 y hST hτ1 hq hQLarge θ hJ₀
  have hBound := le_of_close_left hle hMain
  have hb := ZetaTheory.GradedFamilyApprox.weight_test_cost_bound hT (M := (Fintype.card σ : ℝ)) (by positivity) hσ (by positivity) le_rfl
    hTPos4.le le_rfl
  have hA : 0 ≤ (Fintype.card σ : ℝ) * (70 * sc.e + 40 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.tPowInvPos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have hB : 0 ≤ (Fintype.card σ : ℝ) * (50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T) :=
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (by linarith [sc.tPowInvPos])
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  have h₀ : Le liftAdd (StructuralData.stack fun α => (minVanishingWeights α).toRationalApproximantFamily.toStructuralData) (changeModulus θ q' y)
      ((δ + lowDigitSum sc 1 + 2 * lowDigitSum sc 3) * √(Fintype.card σ)) := le_mono_error2 hBound (by nlinarith)
  have hd := ZetaTheory.PrimePowerApproximation.transfer_le hT hσ (changeModulus θ q' y) hLogQZeroSmall minVanishingWeights h₀ hqTPowFourLeQ hQZeroLower hQLog
  refine le_mono_error2 hd ?_
  have := combined_low_digit_errors_le_four hT
  have hSqrtNonneg := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  nlinarith

end ZetaTheory.PrimePowerApproximation
