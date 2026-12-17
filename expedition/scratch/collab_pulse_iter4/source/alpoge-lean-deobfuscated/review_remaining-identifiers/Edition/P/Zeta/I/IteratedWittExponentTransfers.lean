/- Reading edition
Tracks successive exponent transfers from coordinate zero, verifies gap and weight bounds,
and combines repeated transitions with a final adjustment to propagate valuation
domination.
-/

module
public import P.Zeta.W.WittValuationTransferConditions
public import P.Zeta.G.GapPreservingExponentSchedules
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

variable {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] {f : Λ → ℤ → ℕ}
  {θ : ℝ≥0} {Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 dOffset radiusOffset oOffset epsilonOffset uOffset deltaOffset uMargin deltaMargin : ℝ}

namespace PreservesIndexedData

def transferExponents (e : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => e
  | k + 1 => shiftExponentUp (transferExponents e k) k

theorem transferExponents_succ (e : ℕ → ℕ) (k : ℕ) : transferExponents e (k + 1) = shiftExponentUp (transferExponents e k) k := rfl

theorem transferExponents_apply_of_pos (e : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (j : ℕ) :
    transferExponents e k j = if j = 0 then e 0 - 1 else if j = k then e k + 1 else e j := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hCardNe2
    · rw [transferExponents_succ]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [transferExponents, shiftExponentUp]
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp [transferExponents, shiftExponentUp]
        · simp [transferExponents, shiftExponentUp, Function.update_apply, hj0, hj1]
    · have hkNe : k ≠ 0 := hCardNe2.ne'
      rcases eq_or_ne j 0 with rfl | hj0
      · simp [transferExponents_succ, shiftExponentUp, Function.update_apply, ih hCardNe2, hkNe, hkNe.symm]
      · rcases eq_or_ne j k with rfl | hjk
        · simp [transferExponents_succ, shiftExponentUp, Function.update_apply, ih hCardNe2, hj0, hkNe]
        · rcases eq_or_ne j (k + 1) with rfl | hNe4
          · simp [transferExponents_succ, shiftExponentUp, Function.update_apply, ih hCardNe2, hkNe]
          · simp [transferExponents_succ, shiftExponentUp, Function.update_apply, ih hCardNe2, hj0, hjk, hNe4]

theorem profileWeight_mono (hη : 0 ≤ η) {a b : ℕ} (hab : a ≤ b) : shiftedWeightSum η m f a ≤ shiftedWeightSum η m f b := by
  unfold shiftedWeightSum WeightSystem.wt
  refine Finset.sum_le_sum fun ℓ _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))
  simp only [WeightSystem.indicatorBelow]
  split_ifs <;> simp <;> omega

theorem profileWeight_nonneg (hη : 0 ≤ η) (s : ℕ) : 0 ≤ shiftedWeightSum η m f s := by
  unfold shiftedWeightSum WeightSystem.wt
  refine Finset.sum_nonneg fun ℓ _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => ?_
  exact mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))

theorem width_params_exist {e : ℕ → ℕ} (he0 : 1 ≤ e 0) (hRange15 : ∀ α ≤ m, lo2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hiLevel) (k : ℕ) :
    ∀ α ≤ m, lo2 ≤ transferExponents e k α ∧ (transferExponents e k α : ℝ) + 1 ≤ hiLevel := by
  intro α hα
  obtain ⟨h1, h2⟩ := hRange15 α hα
  rcases Nat.eq_zero_or_pos k with rfl | hCardNe2
  · exact ⟨by simp only [transferExponents]; linarith, by simp only [transferExponents]; linarith⟩
  · rw [transferExponents_apply_of_pos e hCardNe2 α]
    split_ifs with ha0 hak
    · subst ha0
      rw [Nat.cast_sub he0]; push_cast
      exact ⟨by linarith, by linarith⟩
    · subst hak; push_cast
      exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem transferExponents_gap {e : ℕ → ℕ} {S k : ℕ} (hExpStep : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hStep45 : k < S) : Hn * J * 2 ^ transferExponents e k k ≤ (2 : ℝ) ^ transferExponents e k (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hCardNe2
  · have hg := hExpStep 0 hStep45
    show Hn * J * 2 ^ e 0 ≤ (2 : ℝ) ^ e (0 + 1)
    have hp : (0 : ℝ) < 2 ^ e 0 := by positivity
    have hq : (0 : ℝ) < 2 ^ e (0 + 1) := by positivity
    rw [pow_succ] at hg
    by_cases hHnJNonneg : 0 ≤ Hn * J
    · linarith [mul_nonneg hHnJNonneg hp.le]
    · linarith [mul_neg_of_neg_of_pos (not_le.mp hHnJNonneg) hp]
  · rw [transferExponents_apply_of_pos e hCardNe2 k, transferExponents_apply_of_pos e hCardNe2 (k + 1)]
    simpa [hCardNe2.ne'] using hExpStep k hStep45

theorem coe_sub_two_mul_of_le {A : ℝ≥0} {S k : ℕ} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A) (hk : k ≤ S) :
    ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) = A - 2 * k * θ := by
  have hkLeS2 : (k : ℝ) ≤ S := by exact_mod_cast hk
  have hle : 2 * (k : ℝ≥0) * θ ≤ A := by
    rw [← NNReal.coe_le_coe]; push_cast
    have := mul_le_mul_of_nonneg_right hkLeS2 θ.coe_nonneg
    linarith
  rw [NNReal.coe_sub hle]; push_cast; ring

theorem lossWeight (hh : 0 ≤ h) (hη : 0 ≤ η) {A : ℝ≥0} (hA1 : A ≤ 1) {S k : ℕ} (hk : k ≤ S) :
    (A : ℝ) * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 ≤ h * shiftedWeightSum η m f S * Real.log 2 := by
  have hLogBound28 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hALeOne : (A : ℝ) ≤ 1 := by exact_mod_cast hA1
  have hx : 0 ≤ shiftedWeightSum η m f k - shiftedWeightSum η m f 0 := sub_nonneg.2 (profileWeight_mono hη (Nat.zero_le k))
  have hStep45 := profileWeight_mono (m := m) (f := f) hη hk
  have hWeightMono := profileWeight_nonneg (m := m) (f := f) hη 0
  calc (A : ℝ) * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2
      = A * (h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2) := by ring
    _ ≤ 1 * (h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2) :=
        mul_le_mul_of_nonneg_right hALeOne (mul_nonneg (mul_nonneg hh hx) hLogBound28.le)
    _ ≤ h * shiftedWeightSum η m f S * Real.log 2 := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hh) hLogBound28.le

theorem hRow2 (hParams10 : AdjacentTransferCondition w sc h η m f θ Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 uMargin)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hSLeM : S ≤ m)
    (hExpStep : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hRange15 : ∀ α ≤ m, lo2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hiLevel) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * shiftedWeightSum η m f S * Real.log 2 + S * stepCost + dOffset ≤ dBound) (hR : R + S * radiusStep + radiusOffset ≤ radiusBound3)
    (hErrorNonneg18 : 0 ≤ o) (ho : o + S * kStep + oOffset ≤ offsetBound2) (hε0 : 0 ≤ ε) (hε : ε + S * epsilonStep ≤ epsilonBound)
    (hNonneg36 : 0 ≤ kStep) (hEpsilonStepNonneg : 0 ≤ epsilonStep) (hStepCost : 0 ≤ stepCost) (hPairOffsetNonneg : 0 ≤ dOffset) (hKr : 0 ≤ radiusStep) (hRadiusOffsetNonneg : 0 ≤ radiusOffset)
    (hLower11 : 0 ≤ oOffset) (hUc : Uc ≤ U) (hU : hiLevel * Real.log 2 + uMargin + deltaMargin + S * uStep + uOffset ≤ Uc)
    (hKu : 0 ≤ uStep) (hUOffsetNonneg : 0 ≤ uOffset) (hVOffsetNonneg : 0 ≤ deltaMargin) (st : ScaledStageExpansion w sc h η m f e A D R o ε) (k : ℕ)
    (hk : k ≤ S) :
    ∃ st' : ScaledStageExpansion w sc h η m f (transferExponents e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 + k * stepCost) (R + k * radiusStep) (o + k * kStep)
      (ε + k * epsilonStep),
      ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st.y lo Uc δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 (A - 2 * (k : ℝ≥0) * θ) (shiftedWeightSystem m f))) st'.y lo (Uc - k * uStep)
          (δ + k * hDeltaMul2) := by
  have hLogBound28 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.coe_nonneg
  induction k with
  | zero =>
    have h0 : A - 2 * ((0 : ℕ) : ℝ≥0) * θ = A := by simp
    rw [h0]
    obtain ⟨s', hs'⟩ := HasLocalProductExpansion.mono
      (D' := D + A * h * (shiftedWeightSum η m f 0 - shiftedWeightSum η m f 0) * Real.log 2 + ((0 : ℕ) : ℝ) * stepCost)
      (R' := R + ((0 : ℕ) : ℝ) * radiusStep) (o' := o + ((0 : ℕ) : ℝ) * kStep) (ε' := ε + ((0 : ℕ) : ℝ) * epsilonStep)
      (by simp) (by simp) (by simp) (by simp) st
    refine ⟨s', fun δ hδ => ?_⟩
    rw [hs']
    exact dominance_mono_upper_error (by simp) (by simp) hδ
  | succ k ih =>
    have hStep45 : k < S := hk
    obtain ⟨sk, hsk⟩ := ih hStep45.le
    have hStep21 := coe_sub_two_mul_of_le (θ := θ) hA hStep45.le
    have hkLeS2 : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have hkLtM : k < m := lt_of_lt_of_le hStep45 hSLeM
    have h1 : 1 ≤ transferExponents e k k := by
      rcases Nat.eq_zero_or_pos k with rfl | hCardNe2
      · exact he0
      · rw [transferExponents_apply_of_pos e hCardNe2]; split_ifs <;> omega
    have hHalfLe : 1 / 2 + 2 * (θ : ℝ) ≤ ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) := by
      rw [hStep21]
      have := mul_le_mul_of_nonneg_right hkLeS2 hThetaNonneg
      linarith
    have hSubLeOne : A - 2 * (k : ℝ≥0) * θ ≤ 1 := tsub_le_self.trans hA1
    have hx : 0 ≤ shiftedWeightSum η m f k - shiftedWeightSum η m f 0 := sub_nonneg.2 (profileWeight_mono hη (Nat.zero_le k))
    have hDNonneg : 0 ≤ D + A * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 + k * stepCost := by
      have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) hx) hLogBound28.le
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hStepCost
      linarith
    have hInvariant5 : D + A * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 + k * stepCost
        + h * shiftedWeightSum η m f (k + 1) * Real.log 2 + stepCost ≤ dBound := by
      have e1 := lossWeight (m := m) (f := f) hh hη hA1 hStep45.le
      have e2 : h * shiftedWeightSum η m f (k + 1) * Real.log 2 ≤ h * shiftedWeightSum η m f S * Real.log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (profileWeight_mono hη hk) hh) hLogBound28.le
      have hMulLe := mul_le_mul_of_nonneg_right hkLeS2 hStepCost
      linarith
    have hRBound : R + k * radiusStep + radiusStep ≤ radiusBound3 := by
      have := mul_le_mul_of_nonneg_right hkLeS2 hKr; linarith
    have hONonneg2 : 0 ≤ o + k * kStep := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hNonneg36; linarith
    have hOBound2 : o + k * kStep + kStep ≤ offsetBound2 := by
      have := mul_le_mul_of_nonneg_right hkLeS2 hNonneg36; linarith
    have hEpsNonneg : 0 ≤ ε + k * epsilonStep := by have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hEpsilonStepNonneg; linarith
    have hEpsLe4 : ε + k * epsilonStep ≤ epsilonBound := by
      have := mul_le_mul_of_nonneg_right hkLeS2 hEpsilonStepNonneg; linarith
    have hULe : Uc - k * uStep ≤ U := by
      have := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hKu; linarith
    have hUcBound : hiLevel * Real.log 2 + uMargin ≤ Uc - k * uStep := by
      have := mul_le_mul_of_nonneg_right hkLeS2 hKu; linarith
    obtain ⟨s1, hs1⟩ := hParams10 k (transferExponents e k) (A - 2 * (k : ℝ≥0) * θ)
      (D + A * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 + k * stepCost) (R + k * radiusStep) (o + k * kStep)
      (ε + k * epsilonStep) (Uc - k * uStep) hkLtM h1 (transferExponents_gap hExpStep hStep45) (width_params_exist he0 hRange15 k) hHalfLe hSubLeOne hDNonneg hInvariant5 hRBound hONonneg2 hOBound2 hEpsNonneg hEpsLe4
      hULe hUcBound sk
    have hSubEq : A - 2 * (k : ℝ≥0) * θ - 2 * θ = A - 2 * ((k + 1 : ℕ) : ℝ≥0) * θ := by
      rw [tsub_tsub]; congr 1; push_cast; ring
    rw [← hSubEq, transferExponents_succ]
    have hD' : D + A * h * (shiftedWeightSum η m f k - shiftedWeightSum η m f 0) * Real.log 2 + k * stepCost +
        ((A - 2 * (k : ℝ≥0) * θ : ℝ≥0) : ℝ) * h * (shiftedWeightSum η m f (k + 1) - shiftedWeightSum η m f k) * Real.log 2 + stepCost ≤
        D + A * h * (shiftedWeightSum η m f (k + 1) - shiftedWeightSum η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * stepCost := by
      rw [hStep21]
      have hΔ : 0 ≤ h * (shiftedWeightSum η m f (k + 1) - shiftedWeightSum η m f k) * Real.log 2 :=
        mul_nonneg (mul_nonneg hh (sub_nonneg.2 (profileWeight_mono hη (Nat.le_succ k)))) hLogBound28.le
      have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hThetaNonneg) hΔ
      push_cast
      linarith
    obtain ⟨s2, hExpansion⟩ := HasLocalProductExpansion.mono
      (D' := D + A * h * (shiftedWeightSum η m f (k + 1) - shiftedWeightSum η m f 0) * Real.log 2 + ((k + 1 : ℕ) : ℝ) * stepCost)
      (R' := R + ((k + 1 : ℕ) : ℝ) * radiusStep) (o' := o + ((k + 1 : ℕ) : ℝ) * kStep)
      (ε' := ε + ((k + 1 : ℕ) : ℝ) * epsilonStep) hD' (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) s1
    refine ⟨s2, fun δ hδ => ?_⟩
    rw [hExpansion]
    exact dominance_mono_upper_error (by push_cast; linarith) (by push_cast; linarith) (hs1 (δ + k * hDeltaMul2) (hsk δ hδ))

end PreservesIndexedData

open PreservesIndexedData in
theorem transfer_then_reset_zero_exponent (hParams10 : AdjacentTransferCondition w sc h η m f θ Hn J lo2 hiLevel lo U dBound radiusBound3 offsetBound2 epsilonBound stepCost radiusStep kStep epsilonStep uStep hDeltaMul2 uMargin)
    (hRestriction4 : ZeroExponentResetCondition w sc h η m f lo2 hiLevel lo U dBound radiusBound3 offsetBound2 dOffset radiusOffset oOffset epsilonOffset uOffset deltaOffset deltaMargin)
    (hh : 0 ≤ h) (hη : 0 ≤ η) {e : ℕ → ℕ} (he0 : 1 ≤ e 0) {S : ℕ} (hS1 : 1 ≤ S) (hSLeM : S ≤ m)
    (hExpStep : ∀ s < S, Hn * J * 2 ^ (e s + 1) ≤ (2 : ℝ) ^ e (s + 1))
    (hRange15 : ∀ α ≤ m, lo2 + 1 ≤ e α ∧ (e α : ℝ) + 2 ≤ hiLevel) {A : ℝ≥0} (hA : 1 / 2 + 2 * S * (θ : ℝ) ≤ A)
    (hA1 : A ≤ 1) {D R o ε Uc : ℝ} (hD0 : 0 ≤ D)
    (hD : D + 2 * h * shiftedWeightSum η m f S * Real.log 2 + S * stepCost + dOffset ≤ dBound) (hR : R + S * radiusStep + radiusOffset ≤ radiusBound3)
    (hErrorNonneg18 : 0 ≤ o) (ho : o + S * kStep + oOffset ≤ offsetBound2) (hε0 : 0 ≤ ε) (hε : ε + S * epsilonStep ≤ epsilonBound)
    (hNonneg36 : 0 ≤ kStep) (hEpsilonStepNonneg : 0 ≤ epsilonStep) (hStepCost : 0 ≤ stepCost) (hPairOffsetNonneg : 0 ≤ dOffset) (hKr : 0 ≤ radiusStep) (hRadiusOffsetNonneg : 0 ≤ radiusOffset) (hLower11 : 0 ≤ oOffset) (hUc : Uc ≤ U) (hU : hiLevel * Real.log 2 + uMargin + deltaMargin + S * uStep + uOffset ≤ Uc)
    (hKu : 0 ≤ uStep) (hUOffsetNonneg : 0 ≤ uOffset) (hVRateNonneg : 0 ≤ uMargin) (hVOffsetNonneg : 0 ≤ deltaMargin) (st : ScaledStageExpansion w sc h η m f e A D R o ε) :
    ∃ st' : ScaledStageExpansion w sc h η m f (incrementAt e S) (A - 2 * S * θ)
        (D + A * h * shiftedWeightSum η m f S * Real.log 2 + S * stepCost + dOffset) (R + S * radiusStep + radiusOffset) (o + S * kStep + oOffset)
        (ε + S * epsilonStep + epsilonOffset),
      ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 A (shiftedWeightSystem m f))) st.y lo Uc δ →
        PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 (A - 2 * S * θ) (shiftedWeightSystem m f))) st'.y lo (Uc - S * uStep - uOffset)
          (δ + S * hDeltaMul2 + deltaOffset) := by
  have hLogBound28 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSNonneg : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  obtain ⟨sWitness, hsS⟩ := hRow2 hParams10 hh hη he0 hSLeM hExpStep hRange15 hA hA1 hD0 hD hR hErrorNonneg18 ho hε0 hε hNonneg36 hEpsilonStepNonneg hStepCost hPairOffsetNonneg
    hKr hRadiusOffsetNonneg hLower11 hUc hU hKu hUOffsetNonneg hVOffsetNonneg st S le_rfl
  have hDBound8 : D + A * h * (shiftedWeightSum η m f S - shiftedWeightSum η m f 0) * Real.log 2 + S * stepCost + dOffset ≤ dBound := by
    have e1 := lossWeight (m := m) (f := f) hh hη hA1 (le_refl S)
    have e2 : 0 ≤ h * shiftedWeightSum η m f S * Real.log 2 :=
      mul_nonneg (mul_nonneg hh (profileWeight_nonneg hη S)) hLogBound28.le
    linarith
  have hDSNonneg : 0 ≤ D + A * h * (shiftedWeightSum η m f S - shiftedWeightSum η m f 0) * Real.log 2 + S * stepCost := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh)
      (sub_nonneg.2 (profileWeight_mono (m := m) (f := f) hη (Nat.zero_le S)))) hLogBound28.le
    have := mul_nonneg hSNonneg hStepCost
    linarith
  obtain ⟨restricted, hRestrict⟩ := hRestriction4 (e 0) (transferExponents e S) (A - 2 * (S : ℝ≥0) * θ)
    (D + A * h * (shiftedWeightSum η m f S - shiftedWeightSum η m f 0) * Real.log 2 + S * stepCost) (R + S * radiusStep) (o + S * kStep)
    (ε + S * epsilonStep) (Uc - S * uStep) (width_params_exist he0 hRange15 S)
    ⟨by linarith [(hRange15 0 (Nat.zero_le m)).1], by linarith [(hRange15 0 (Nat.zero_le m)).2]⟩
    (tsub_le_self.trans hA1) hDSNonneg hDBound8 hR (by have := mul_nonneg hSNonneg hNonneg36; linarith) ho
    (by have := mul_nonneg hSNonneg hKu; linarith) (by linarith) sWitness
  have hUpdateEq : Function.update (transferExponents e S) 0 (e 0) = incrementAt e S := by
    funext j
    rcases eq_or_ne j 0 with rfl | hj0
    · simp [incrementAt, (show S ≠ 0 by omega).symm]
    · simp [incrementAt, Function.update_apply, transferExponents_apply_of_pos e hS1, hj0]
  rw [← hUpdateEq]
  have hfin : D + A * h * (shiftedWeightSum η m f S - shiftedWeightSum η m f 0) * Real.log 2 + S * stepCost + dOffset ≤
      D + A * h * shiftedWeightSum η m f S * Real.log 2 + S * stepCost + dOffset := by
    have := mul_nonneg (mul_nonneg (mul_nonneg A.coe_nonneg hh) (profileWeight_nonneg (m := m) (f := f) hη 0)) hLogBound28.le
    linarith
  obtain ⟨expansionWitness, hExpansionMono⟩ := HasLocalProductExpansion.mono (D' := D + A * h * shiftedWeightSum η m f S * Real.log 2 + S * stepCost + dOffset)
    (R' := R + S * radiusStep + radiusOffset) (o' := o + S * kStep + oOffset) (ε' := ε + S * epsilonStep + epsilonOffset) hfin le_rfl le_rfl le_rfl restricted
  refine ⟨expansionWitness, fun δ hδ => ?_⟩
  rw [hExpansionMono]
  exact hRestrict _ (hsS δ hδ)

end ZetaTheory.MatrixExpBound
