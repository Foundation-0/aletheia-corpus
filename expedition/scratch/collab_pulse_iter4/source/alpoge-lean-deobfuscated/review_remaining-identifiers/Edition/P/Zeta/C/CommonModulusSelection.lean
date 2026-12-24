/- Reading edition
Picks a natural modulus Q whose logarithm lies in the admissible window and exceeds
R·T^c', then uses it to supply box approximants for every index simultaneously.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

private theorem exists_modulus_in_log_window2 (c' : ℕ) {T Θ height6 : ℝ} (hΘ : 100 ≤ Θ)
    (hThetaPowLe21 : Θ ^ (4000 * (c' + 1)) ≤ T) (hR : 1 ≤ height6) (hLogBound28 : Real.log height6 ≤ Θ ^ 2) :
    ∃ Q : ℕ, 1 ≤ Q ∧ height6 * T ^ c' ≤ Q ∧ T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ T ^ (1 / 1000 : ℝ) / 2 := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hOneLeT : 1 ≤ T := le_trans (one_le_pow₀ hOneLeTheta) hThetaPowLe21
  have hTPos2 : 0 < T := by linarith
  set s := T ^ (1 / 2000 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hTPos2 _
  have hThetaPowLeS : Θ ^ (2 * (c' + 1)) ≤ s := by
    have h1 : (Θ ^ (2 * (c' + 1))) ^ (2000 : ℕ) ≤ T := by
      rw [← pow_mul]; convert hThetaPowLe21 using 2; ring
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    rw [hs]; convert h2 using 2; norm_num
  have hScaledSuccLeS : (4000 : ℝ) * (c' + 1) ≤ s := by
    have hb := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 9999) (c' + 1)
    have hTenThousandPowLeThetaPow : (10000 : ℝ) ^ (c' + 1) ≤ Θ ^ (2 * (c' + 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
    norm_num at hb
    have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
    nlinarith
  have hThetaSqLeS : Θ ^ 2 ≤ s := le_trans (pow_le_pow_right₀ hOneLeTheta (by omega)) hThetaPowLeS
  have hLogSLeS : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos hs0]
  have hLogTEqMulLogS : Real.log T = 2000 * Real.log s := by
    rw [hs, Real.log_rpow hTPos2]; ring
  have hc : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  set B := s * (1 + 2000 * c') with hB
  set X := max (height6 * T ^ c') (Real.exp s) with hX
  have hX1 : 1 ≤ X := le_max_of_le_right (Real.one_le_exp hs0.le)
  have hXB : X ≤ Real.exp B := by
    refine max_le ?_ (Real.exp_le_exp.mpr (by nlinarith))
    have hRPos : 0 < height6 := by linarith
    have e1 : height6 * T ^ c' = Real.exp (Real.log height6 + c' * Real.log T) := by
      rw [Real.exp_add, Real.exp_log hRPos, Real.exp_nat_mul, Real.exp_log hTPos2]
    rw [e1, Real.exp_le_exp, hLogTEqMulLogS]
    nlinarith
  have hXLeCeil : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hCeilLeTwiceX : (⌈X⌉₊ : ℝ) ≤ 2 * X := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X); linarith
  have hCeilPos : (0 : ℝ) < ⌈X⌉₊ := by linarith
  refine ⟨⌈X⌉₊, ?_, le_trans (le_max_left _ _) hXLeCeil, ?_, ?_⟩
  · exact_mod_cast (le_trans hX1 hXLeCeil)
  · rw [← Real.log_exp s]
    exact Real.log_le_log (Real.exp_pos s) (le_trans (le_max_right _ _) hXLeCeil)
  · have hTRootEqSSq : T ^ (1 / 1000 : ℝ) = s ^ 2 := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hTPos2.le]; norm_num
    have hl : Real.log (⌈X⌉₊ : ℝ) ≤ Real.log 2 + B := by
      calc Real.log (⌈X⌉₊ : ℝ) ≤ Real.log (2 * Real.exp B) :=
            Real.log_le_log hCeilPos (by linarith)
        _ = Real.log 2 + B := by rw [Real.log_mul (by norm_num) (Real.exp_pos B).ne', Real.log_exp]
    have hLogTwoLe : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [hTRootEqSSq]
    have hm := mul_le_mul_of_nonneg_left hScaledSuccLeS hs0.le
    nlinarith

theorem exists_common_modulus_box_approx (hH : BandApproximantExists) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    (∀ (α : CoordIndex2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q (windowIndicatorSum g i₀ kl logTwoSteps α))) →
    ∀ height6 : ℝ, 1 ≤ height6 → Real.log height6 ≤ Θ ^ 2 →
    ∃ (Q : ℕ) (_ : NeZero Q), height6 * sc.T ^ c' ≤ Q ∧ Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 ∧
      Nonempty (∀ α : CoordIndex2 κ m, w.VanishingWeights sc Q (windowIndicatorSum g i₀ kl logTwoSteps α)) := by
  refine ⟨0, 4000 * (c' + 1), ?_⟩
  intro w sc g _ ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS hScaleAux height6 hR hLogBound28
  obtain ⟨Q, hQ, hQR, hLogQ, hQLe⟩ := exists_modulus_in_log_window2 c' hS.theta_ge_hundred hS.baseLe2 hR hLogBound28
  have : NeZero Q := ⟨by omega⟩
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  exact ⟨Q, inferInstance, hQR, hQLe, ⟨fun α => (hScaleAux α Q hLogQ hLogUpperQLeTRoot).some⟩⟩

end ZetaTheory.Filter
