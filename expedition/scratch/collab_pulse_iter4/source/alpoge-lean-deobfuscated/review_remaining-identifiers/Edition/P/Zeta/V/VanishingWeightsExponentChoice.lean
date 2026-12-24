/- Reading edition
Shows a single exponent exists so that, for admissible profiles and moduli in a suitable
range, every shifted indicator profile has vanishing weights for the rescaled data.
-/

module

public import P.Zeta.B.BoundedStepVanishingWeights
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.D.DepthProfileConstructionStatements

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ParameterSelection

open ZeroEstimates

theorem exists_exponent_vanishing_weights : ∃ lowerWeights : ℕ, ∀ cutBoxAtSix c : ℕ, (cutBoxAtSix + 1) * lowerWeights ≤ c → 20 * (cutBoxAtSix + 2) ≤ c →
    ∀ (w : ZeroEstimates.Setup2) {B x : ℝ} {sc sc' : InfiniteDepthScaling} {h : ℝ}, FinitePlace2 c B x sc h →
    sc'.ω = sc.ω → sc'.n = sc.n → sc'.T = sc.T → sc'.e = (sc.T ^ (cutBoxAtSix + 1))⁻¹ → sc'.τ = sc.τ →
    sc'.G = sc.G → sc'.lo = sc.lo → sc'.Y = sc.Y →
    ∀ {β₀ η : ℝ} {n N M : ℕ} (f : Fin N → ℤ → ℕ), 0 < β₀ → β₀ ≤ 1 / 100 → 0 < η → η ≤ 1 / 50 →
    ((levelCount2 β₀ η : ℤ) : ℝ) ≤ sc.T → (∀ t, isAdmissibleProfile β₀ η n (f t)) → n ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (h * sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α : Fin N × Fin n × Fin M,
      w.VanishingWeights sc' q (WeightSystem.toBoundedStep (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) h η)) := by
  obtain ⟨lowerWeights, hExponentSpec⟩ := ZetaTheory.exists_vanishing_weights_of_bounded_steps
  refine ⟨lowerWeights, ?_⟩
  intro cutBoxAtSix c hc1 _ w B x sc sc' h hs hω hn hT he hτ hG hlo hY β₀ η n N M f hBeta _ hEta hGridBound hK hW hnn
    q _ hOneLeQ4 hTwoLe7
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hOneLeH : (1 : ℝ) ≤ h := hOneLeTPow.trans hs.hPowLeH
  have hExponentLeC : lowerWeights ≤ c := le_trans (Nat.le_mul_of_pos_left lowerWeights (Nat.succ_pos cutBoxAtSix)) hc1
  have hTT' : sc.T ≤ sc.T ^ (cutBoxAtSix + 1) := le_self_pow₀ hOneLeT (Nat.succ_ne_zero cutBoxAtSix)
  have hNestedTPowLe : (sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights ≤ sc.T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLeT hc1
  have hNestedTPowPos : 0 < (sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights := pow_pos (pow_pos hTPos _) _
  have hScaledPowLe : (h * sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights ≤ (h * sc.T) ^ c := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hOneLeH hExponentLeC) hNestedTPowLe hNestedTPowPos.le (pow_nonneg (by linarith) _)
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights)⁻¹ := inv_anti₀ hNestedTPowPos hNestedTPowLe
  have hIndexNonneg : 0 ≤ levelCount2 β₀ η := by
    unfold levelCount2
    exact Int.ceil_nonneg (div_pos hBeta hEta).le
  have hIndexToNatCast : (((levelCount2 β₀ η).toNat : ℕ) : ℝ) = ((levelCount2 β₀ η : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hIndexNonneg]
  have hIndexMulEtaLeOne : (((levelCount2 β₀ η).toNat : ℕ) : ℝ) * η ≤ 1 := by
    rw [hIndexToNatCast]
    have h1 : ((levelCount2 β₀ η : ℤ) : ℝ) < β₀ / η + 1 := by
      unfold levelCount2
      exact Int.ceil_lt_add_one _
    have h2 : (β₀ / η + 1) * η = β₀ + η := by
      rw [add_mul, div_mul_cancel₀ _ hEta.ne', one_mul]
    have h3 := mul_lt_mul_of_pos_right h1 hEta
    linarith
  let g : ExtendedGridPoint := ⟨h, η, (levelCount2 β₀ η).toNat, by linarith, hEta, hGridBound⟩
  have hScaleParams : GridParameters lowerWeights sc' g (sc.T ^ (cutBoxAtSix + 1)) := by
    unfold GridParameters
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (((levelCount2 β₀ η).toNat : ℕ) : ℝ) ≤ _
      rw [hIndexToNatCast]
      exact hK.trans hTT'
    · show Real.exp ((((levelCount2 β₀ η).toNat : ℕ) : ℝ) * η) ≤ _
      calc Real.exp _ ≤ Real.exp 1 := Real.exp_le_exp.2 hIndexMulEtaLeOne
        _ ≤ 3 := (Real.exp_one_lt_d9.trans (by norm_num)).le
        _ ≤ sc.T := by linarith [sc.hundred_le_T]
        _ ≤ _ := hTT'
    · exact hNestedTPowLe.trans hs.hPowLeH
    · rw [hlo]
      exact hScaledPowLe.trans hs.lamLower
    · rw [hω]
      exact hScaledPowLe.trans hs.lambdaLe
    · rw [hlo]
      exact hs.lowerBound4
    · rw [hω, hlo]
      intro P hP
      obtain ⟨h1, h2⟩ := hs.thin P hP
      refine ⟨h1, h2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    · rw [hY, hlo]
      exact hs.tauLe
  have hτ' : sc'.τ ≤ ((sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights)⁻¹ := by
    rw [hτ]
    have he0 := sc.tPowInvPos
    have hEDivTNonneg : 0 ≤ sc.e / sc.T := div_nonneg he0.le hTPos.le
    have hEDivTLeE : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT
    have hi1 : (sc.T ^ c)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hOneLeTPow
    have he1 := hs.power_bound
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ sc.e / sc.T := pow_le_of_le_one hEDivTNonneg (by linarith) (by norm_num)
      _ ≤ _ := by linarith
  have hShiftedFamilySpec : ∀ α : Fin N × Fin n × Fin M,
      (WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1).withinBounds sc'.n 0 (levelCount2 β₀ η) := by
    intro α
    obtain ⟨hle, hsupp⟩ := hW α.1
    refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hIndexCondition => ?_⟩
    · simp only [WeightSystem.indicatorBelow]
      split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
    · simp only [WeightSystem.indicatorBelow]
      split_ifs <;> first | exact le_rfl | exact zero_le_one
    · simp only [WeightSystem.indicatorBelow]
      have := hle k
      rw [hn] at hj
      exact if_neg (by omega)
    · have hj : j < f α.1 k - α.2.1 := by
        by_contra hc
        exact hIndexCondition (by simp only [WeightSystem.indicatorBelow]; exact if_neg hc)
      have hf : f α.1 k ≠ 0 := by omega
      obtain ⟨h0, h1⟩ := hsupp k hf
      refine ⟨h0, ?_⟩
      have h2 : ((k : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hEta).2 h1
      have h3 : (((k + 1 : ℤ)) : ℝ) ≤ ((levelCount2 β₀ η : ℤ) : ℝ) := by
        push_cast
        unfold levelCount2
        exact h2.trans (Int.le_ceil _)
      have h4 : k + 1 ≤ levelCount2 β₀ η := by exact_mod_cast h3
      omega
  have hk : levelCount2 β₀ η ≤ (g.K : ℤ) := Int.self_le_toNat _
  have hDepthScaleLeQ : sc'.Y ^ sc'.n * (g.β * sc.T ^ (cutBoxAtSix + 1)) ^ lowerWeights ≤ q := by
    rw [hY, hn]
    exact hOneLeQ4
  have hQLeExpT : (q : ℝ) ≤ Real.exp sc'.T := by
    rw [hT]
    exact hTwoLe7
  exact hExponentSpec w sc' g (sc.T ^ (cutBoxAtSix + 1)) (by rw [hT]; exact hTT') (by rw [he]) hScaleParams
    (by rw [hG]; exact hScaledPowLe.trans hs.scaleCondition) hτ' (by rw [hτ]; exact hs.hLowScale)
    (fun α : Fin N × Fin n × Fin M => WeightSystem.indicatorBelow fun k => f α.1 k - α.2.1) (levelCount2 β₀ η) hShiftedFamilySpec hk
    q hDepthScaleLeQ hQLeExpT

end ZetaTheory.GridApproximation.ParameterSelection
