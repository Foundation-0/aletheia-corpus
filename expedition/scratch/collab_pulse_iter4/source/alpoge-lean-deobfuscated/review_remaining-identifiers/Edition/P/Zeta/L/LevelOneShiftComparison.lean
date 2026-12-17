/- Reading edition
Proves 32/T ≤ L1 and a binary entropy estimate. Bounds shifted boxed lifts by L1 and
concludes that lifted families with dominated weights satisfy the shift comparison
relation at level one.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.S.ScaleConstantBounds
public import P.ZeroEstimates.V.VanishingWeightShiftStability
public import P.ZeroEstimates.C.ConeDistanceAndToleranceTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ShiftLevelOne

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem thirty_two_div_T_le_level_one (hT : isAdmissible2 sc) : 32 / sc.T ≤ lowDigitSum sc 1 := by
  have hThousandLe2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hThousandLe2
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hTPos _
  have huNeZero : u ≠ 0 := hu0.ne'
  have hTEqUCube : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLowDigitSumEqInvU : lowDigitSum sc 1 = u⁻¹ := by
    unfold lowDigitSum; rw [pow_one, Real.rpow_neg hTPos.le, ← hu]
  have hTenLeU : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 3 < 10 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTEqUCube] at hThousandLe2
    exact (not_le.2 hlt) hThousandLe2
  rw [hLowDigitSumEqInvU, hTEqUCube, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem binEntropy_add_le_sq_of_small {π L x : ℝ} (h0 : 0 ≤ π) (hx : 0 < x) (hx1 : x ≤ 1 / 100) (hπ : π ≤ x ^ 4)
    (hL : π * L ≤ x ^ 2) : Real.binEntropy π + π * L ≤ (2 * x) ^ 2 := by
  have hPowLeOne4 : x ^ 4 ≤ 1 := pow_le_one₀ hx.le (by linarith)
  have hb := binEntropy_le_three_mul_rpow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ x ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (x ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = x ^ 3 := by rw [← Real.rpow_natCast x 4, ← Real.rpow_mul hx.le]; norm_num
  have hx3 : x ^ 3 ≤ x ^ 2 := by
    have := mul_le_mul_of_nonneg_left (by linarith : x ≤ 1) (sq_nonneg x)
    nlinarith
  nlinarith

theorem dist_shift_box_le_level_one (hT : isAdmissible2 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : SampleDomain → ZMod q}
    {Y' : SampleDomain → ZMod q'} (hXY : Uniform2 (pair2 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (shift2 X (lift2 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ lowDigitSum sc 1 := by
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  have hX' : Uniform2 (shift2 X (lift2 Y')) :=
    (Indep.shearMatrix hX hIndepXY fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tauPos
  have hThousandLe2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hTFourthPos : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hQRatioLeInvTFourth : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ hTFourthPos]; exact hq
  have hTauLeInvTFourth : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tauBound2
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have hInvTFourthNonneg : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hTFourthPos.le
  obtain ⟨τ₀, hTauZeroDef⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have hTauZeroNonneg : 0 ≤ τ₀ := by rw [hTauZeroDef]; positivity
  have hTau0Le : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [hTauZeroDef]; linarith
  have hInvTFourthLeHundredth : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans hHundredLeT (le_self_pow₀ (by linarith) (by norm_num)))
  have hTauZeroLeHalf : τ₀ ≤ 1 / 2 := by linarith
  have hEntropyBound : entropyScale τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hPowLeOne4 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hTau0Le hTFourthPos.le
      rwa [mul_assoc, inv_mul_cancel₀ hTFourthPos.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hTauZeroNonneg
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := binEntropy_add_le_sq_of_small hTauZeroNonneg hx hx1 (by rw [hPowLeOne4]; linarith) hL
    unfold entropyScale
    rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
    exact Real.sqrt_le_sqrt hb
  have hDistMost : sc.ω.ForMostGoodPrimes (1 / 2) fun P =>
      dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) ≤ 4 * sc.e + 4 * entropyScale τ₀ sc.T := by
    have n₁ : sc.ω.ForMostGoodPrimes sc.e _ := J.names _ hX'
    have n₂ : sc.ω.ForMostGoodPrimes sc.e _ := J.names X hX
    have n₃ : sc.ω.ForMostGoodPrimes sc.e _ := J'.names Y' hY
    refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω n₁ n₂) n₃)
      (by linarith) ?_
    rintro P hP ⟨⟨h₁, h₂⟩, h₃⟩
    have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
    have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hP
    have hPowLeYPow : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) hPLeY _
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    have hnLogPLeT : sc.n * Real.log P ≤ sc.T :=
      (mul_le_mul_of_nonneg_left (Real.log_le_log hP0 hPLeY) (Nat.cast_nonneg _)).trans sc.depthBound2
    obtain ⟨E, eHat, hPairNondeg, hE, hIndep, hsum⟩ := exists_pair_shift_approximation hXY ((P : ℕ) ^ sc.n)
    obtain ⟨hELaw, hEHatNondeg, hIndepEEHat⟩ := nondegenerate_pair_iff.1 hPairNondeg
    have hPrimePowDivQLeTauTenth : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hQPos]; push_cast; linarith only [hPowLeYPow, J.hat]
    have hRatioLe : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q' ≤ sc.τ / 10 := by
      rw [div_le_iff₀ hqPrimePos]; push_cast; linarith only [hPowLeYPow, J'.hat]
    have hSumNondegenerate : Uniform2 fun ω => E ω + eHat ω := (Indep.shearMatrix hEHatNondeg hIndepEEHat.symm fun c => Equiv.addLeft c).1
    obtain ⟨E₁, hEApprox⟩ := J.exists_nondegenerate_approx2 w hX' P hP
    have hpr := IsApproximateReduction.disagreement_le_add2 hEApprox (⟨hSumNondegenerate, hsum⟩ : IsApproximateReduction _ (fun ω => E ω + eHat ω) (lift2 (shift2 X (lift2 Y'))))
    have hc := w.dist_cone_le_of_prob_ne P J.toBoundedStep J.le_one hEApprox.exists_uniform_multiplier_of_lifts hSumNondegenerate (τ₀ := τ₀)
      (hpr.trans (by rw [hTauZeroDef]; linarith)) hTauZeroLeHalf hnLogPLeT
    have d₁ := h₁ E₁ (IsApproximateReduction.mono hEApprox (by linarith))
    have d₂ := h₂ E ⟨hELaw, by linarith⟩
    have d₃ := h₃ eHat ⟨hEHatNondeg, by linarith⟩
    have hcone : w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat =
        w.cone2 P sc.n a E ⊞₂ w.cone2 P sc.n a' eHat := by
      simp only [Setup2.cone2, dif_pos h7]
      rw [← (w.core P).pushforward_add, ← (w.core P).pushforward_add]
      congr 1
      have := ZeroEstimates.Cone.layeredDigitSum_shear_invariant (w.sys P h7) J.toBoundedStep J'.toBoundedStep 0 (fun m μ _ => by simpa using ha m μ) 1 1 hPairNondeg
      simpa using this
    have d₁' : dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y')))) (w.cone2 P sc.n a fun ω => E ω + eHat ω) ≤
        sc.e + 4 * entropyScale τ₀ sc.T := (dist_triangle _ _ _).trans (add_le_add d₁ hc)
    calc dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
          (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y'))
        ≤ dist (w.A.restrictValue P (J.Y (shift2 X (lift2 Y'))) ⊞₂ w.A.restrictValue P (J'.Y Y'))
            (w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat) +
          dist (w.cone2 P sc.n a (fun ω => E ω + eHat ω) ⊞₂ w.cone2 P sc.n a' eHat)
            (w.A.restrictValue P (J.Y X) ⊞₂ w.A.restrictValue P (J'.Y Y')) := dist_triangle _ _ _
      _ ≤ ((sc.e + 4 * entropyScale τ₀ sc.T) + sc.e) + (sc.e + sc.e) := by
          refine add_le_add (le_trans (dist_box_eq_of_compatible _ _ _ _) (add_le_add d₁' d₃)) ?_
          rw [hcone]
          refine le_trans (dist_box_eq_of_compatible _ _ _ _) ?_
          rw [dist_comm (w.cone2 P sc.n a E), dist_comm (w.cone2 P sc.n a' eHat)]
          exact add_le_add d₂ d₃
      _ = 4 * sc.e + 4 * entropyScale τ₀ sc.T := by ring
  have hG : 100 ≤ sc.G := le_trans sc.hundred_le_T sc.threshold_le_half
  have heLeOne : sc.e ≤ 1 := by linarith
  have hGLeDiv : sc.G ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]; nlinarith only [heLeOne, hG, he]
  have key := w.dist_boxAdd_le_of_most_reductions sc (J.approx _ hX') (J.approx X hX) (J'.mean Y' hY) (J'.approx Y' hY)
    (by linarith) (by linarith) (by linarith) (by linarith) hDistMost
  have h32 := thirty_two_div_T_le_level_one hT
  have hTBound := ScaleConstantBounds.thousand_T_e_le_level_one hT
  have hScaledELe : 48 * sc.e ≤ 1000 * sc.T * sc.e := by nlinarith
  have hSixteenDivTEqHalf : 16 / sc.T = (32 / sc.T) / 2 := by ring
  have hFourEntropyLe : 4 * entropyScale τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith

theorem le_shift_lifts {a b : ℕ → ℝ → ℝ≥0} (hab : ∀ m μ, a m μ ≤ b m μ) {Q Q' : ℕ} [NeZero Q]
    [NeZero Q'] (J : w.VanishingWeights sc Q a) (J' : w.VanishingWeights sc Q' b) (hQ : (Q' : ℝ) * sc.T ^ 4 ≤ Q) (hT : isAdmissible2 sc) :
    Le (addLiftedResidue Q Q') J.toRationalApproximantFamily.toStructuralData J'.toRationalApproximantFamily.toStructuralData (lowDigitSum sc 1) := by
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X hAXNondeg => ?_⟩
  have hShiftEq : (fun o => addLiftedResidue Q Q' (A o) (X o)) = shift2 A (lift2 X) := by
    funext o; simp [addLiftedResidue, shift2, lift2]
  show dist (J.Y A ⊞₂ J'.Y X) (J.Y (fun o => addLiftedResidue Q Q' (A o) (X o)) ⊞₂ J'.Y X) ≤ lowDigitSum sc 1
  rw [hShiftEq, dist_comm]
  exact dist_shift_box_le_level_one hT J J' hab hAXNondeg hQ

end ZetaTheory.PrimePowerApproximation.ShiftLevelOne
