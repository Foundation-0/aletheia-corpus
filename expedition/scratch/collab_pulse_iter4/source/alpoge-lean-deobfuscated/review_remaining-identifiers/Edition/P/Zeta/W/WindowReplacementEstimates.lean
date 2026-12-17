/- Reading edition
Under scale hypotheses, bounds scale profiles and the distance change when replacing a
coordinate in a box sum. It also shows box sums of independent centered pieces commute and
cancel in distance.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.B.BoxAssociativityGramBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WindowReplacement

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.PrimePowerApproximation

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0}

theorem thousand_div_T_le_scale (hT : isAdmissible2 sc) : 1000 / sc.T ≤ lowDigitSum sc 1 := by
  have h6 : (10 : ℝ) ^ 6 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) h6
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := hu ▸ Real.rpow_pos_of_pos hTPos _
  have hTEqUCube : sc.T = u ^ 3 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hLowDigitSumEqInvU : lowDigitSum sc 1 = u⁻¹ := by
    unfold lowDigitSum; rw [pow_one, Real.rpow_neg hTPos.le, ← hu]
  have hHundredLeU : 100 ≤ u := by
    by_contra h
    rw [not_le] at h
    have hlt : u ^ 3 < 100 ^ 3 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    rw [hTEqUCube] at h6
    norm_num at hlt h6
    linarith
  rw [hLowDigitSumEqInvU, hTEqUCube, div_le_iff₀ (by positivity)]
  have h3 : u⁻¹ * u ^ 3 = u ^ 2 := by field_simp
  rw [h3]
  nlinarith

theorem profile_le_four_div_T (hT : isAdmissible2 sc) {τ₀ : ℝ} (hTau0Nonneg : 0 ≤ τ₀) (hTau0Le : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹) :
    entropyScale τ₀ sc.T ≤ 4 / sc.T := by
  have hThousandLe2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPowLe11 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hx : (0 : ℝ) < 2 / sc.T := by positivity
  have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hPowLeOne4 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
  have hInvPos : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hTPowLe11.le
  have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hTau0Le hTPowLe11.le
    rwa [mul_assoc, inv_mul_cancel₀ hTPowLe11.ne', mul_one] at this
  have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hTau0Nonneg
    have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
    rw [e1]; linarith
  have hb := ShiftLevelOne.binEntropy_add_le_sq_of_small hTau0Nonneg hx hx1 (by rw [hPowLeOne4]; linarith) hL
  unfold entropyScale
  rw [show 4 / sc.T = √((2 * (2 / sc.T)) ^ 2) by rw [Real.sqrt_sq (by positivity)]; ring]
  exact Real.sqrt_le_sqrt hb

theorem dist_replace_coordinate_le (hT : isAdmissible2 sc) {q q' : ℕ} [NeZero q] [NeZero q'] {a a' : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q' a') (ha : ∀ m μ, a m μ ≤ a' m μ) {X : SampleDomain → ZMod q}
    {Y' : SampleDomain → ZMod q'} (hXY : Uniform2 (pair2 X Y')) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) :
    dist (J.Y (shift2 X (lift2 Y')) ⊞₂ J'.Y Y') (J.Y X ⊞₂ J'.Y Y') ≤ 24 * sc.e + 16 / sc.T := by
  obtain ⟨hX, hY, hIndepXY⟩ := nondegenerate_pair_iff.1 hXY
  have hX' : Uniform2 (shift2 X (lift2 Y')) :=
    (Indep.shearMatrix hX hIndepXY fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod q)).1
  have hτ : 0 < sc.τ := sc.tauPos
  have hThousandLe2 : (10 : ℝ) ^ 3 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have he : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hTPowLe11 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hQRatioLeInvTFourth : (q' : ℝ) / q ≤ (sc.T ^ 4)⁻¹ := by
    rw [div_le_iff₀ hQNonneg2, inv_mul_eq_div, le_div_iff₀ hTPowLe11]; exact hq
  have hTauLeInvTFourth : sc.τ ≤ (sc.T ^ 4)⁻¹ := by
    have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tauBound2
    have h2 : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := h1
      _ ≤ 1 / sc.T ^ 4 := by gcongr
      _ = (sc.T ^ 4)⁻¹ := one_div _
  have hInvPos : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hTPowLe11.le
  obtain ⟨τ₀, hTauZeroDef⟩ : ∃ τ₀ : ℝ, τ₀ = sc.τ / 10 + (sc.τ / 10 + sc.τ / 10 + (sc.T ^ 4)⁻¹) := ⟨_, rfl⟩
  have hTau0Nonneg : 0 ≤ τ₀ := by rw [hTauZeroDef]; positivity
  have hTau0Le : τ₀ ≤ 2 * (sc.T ^ 4)⁻¹ := by rw [hTauZeroDef]; linarith
  have hInvTFourthLeHundredth : (sc.T ^ 4)⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans hHundredLeT (le_self_pow₀ (by linarith) (by norm_num)))
  have hTauZeroLeHalf : τ₀ ≤ 1 / 2 := by linarith
  have hEntropyBound : entropyScale τ₀ sc.T ≤ 4 / sc.T := by
    have hx : (0 : ℝ) < 2 / sc.T := by positivity
    have hx1 : 2 / sc.T ≤ 1 / 100 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hPowLeOne4 : (2 / sc.T) ^ 4 = 16 * (sc.T ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
    have h4 : τ₀ * sc.T ^ 4 ≤ 2 := by
      have := mul_le_mul_of_nonneg_right hTau0Le hTPowLe11.le
      rwa [mul_assoc, inv_mul_cancel₀ hTPowLe11.ne', mul_one] at this
    have hL : τ₀ * sc.T ≤ (2 / sc.T) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h5 : τ₀ * sc.T ^ 3 ≤ τ₀ * sc.T ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) hTau0Nonneg
      have e1 : τ₀ * sc.T * sc.T ^ 2 = τ₀ * sc.T ^ 3 := by ring
      rw [e1]; linarith
    have hb := ShiftLevelOne.binEntropy_add_le_sq_of_small hTau0Nonneg hx hx1 (by rw [hPowLeOne4]; linarith) hL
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
      rw [div_le_iff₀ hQNonneg2]; push_cast; linarith only [hPowLeYPow, J.hat]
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
  have hFourEntropyLe : 4 * entropyScale τ₀ sc.T ≤ 16 / sc.T := by
    have : 4 * (4 / sc.T) = 16 / sc.T := by ring
    linarith
  linarith


theorem lower_tail_factor_le_two_div_pow {q Q : ℕ} [NeZero q] [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) :
    (q : ℝ) / Q ≤ 1 / 4 ∧ 0 ≤ 2 * ((q : ℝ) / Q) + 2 * sc.τ ∧
      2 * ((q : ℝ) / Q) + 2 * sc.τ ≤ 2 * (sc.T ^ 4)⁻¹ := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos2 : (0 : ℝ) < sc.T := by linarith
  have hQNonneg2 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hTPowLe11 : (0 : ℝ) < sc.T ^ 4 := by positivity
  have hTSixPos : (0 : ℝ) < sc.T ^ 6 := by positivity
  have hTPowTenPos : (0 : ℝ) < sc.T ^ 10 := by positivity
  have hqDivQLeInvTPowTen : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ hTPowTenPos]; exact hQ
  have h6 : (4 : ℝ) ≤ sc.T ^ 6 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeT 6)
  have h4 : (1 : ℝ) ≤ sc.T ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeT 4)
  have hsplit : (sc.T ^ 10)⁻¹ = (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  have hInvTPowSixLeQuarter : (sc.T ^ 6)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact (inv_le_inv₀ hTSixPos (by norm_num)).2 h6
  have hInvTPowFourLeOne : (sc.T ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h4
  have hInvTFourthNonneg : 0 ≤ (sc.T ^ 4)⁻¹ := inv_nonneg.2 hTPowLe11.le
  have hInvTPowMulLeQuarter : (sc.T ^ 4)⁻¹ * (sc.T ^ 6)⁻¹ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) :=
    mul_le_mul_of_nonneg_left hInvTPowSixLeQuarter hInvTFourthNonneg
  have hTauPos : 0 < sc.τ := sc.tauPos
  have he0 : 0 < sc.e := sc.tPowInvPos
  have he1 : sc.e ≤ 1 / 100 := sc.e_le_one_hundredth
  have hτ : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tauBound2
  have hePowFourLeQuarter : sc.e ^ 4 ≤ 1 / 4 := by
    have : sc.e ^ 4 ≤ (1 / 100) ^ 4 := pow_le_pow_left₀ he0.le he1 4
    linarith [show ((1 : ℝ) / 100) ^ 4 ≤ 1 / 4 by norm_num]
  have hτ' : sc.τ ≤ (sc.T ^ 4)⁻¹ * (1 / 4) := by
    calc sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := hτ
      _ = sc.e ^ 4 * (sc.T ^ 4)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (1 / 4) * (sc.T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right hePowFourLeQuarter hInvTFourthNonneg
      _ = (sc.T ^ 4)⁻¹ * (1 / 4) := mul_comm _ _
  have hr0 : 0 ≤ (q : ℝ) / Q := by positivity
  refine ⟨by linarith, by linarith, by linarith⟩

theorem box_assoc_of_indep_fixed_by_stabilizer {Γ Δ : Type} {L : SampleDomain → Γ} {L' : SampleDomain → Δ} (hIndep57 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.mean2 = 0) (hxL : Invariant2 L x) (hy : Invariant2 L' y) (hy' : Invariant2 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : InFixedPolar (0 : w.A.M.F) := polar_of_firstMoment_eq_zero (by rw [Filtration2.first_moment_eq_zero2])
  have hXAddZero : InFixedPolar (x ⊞₂ 0) := by rw [box_zero]; exact polar_of_firstMoment_eq_zero hx
  have h := (indep_product_formulas (W := w.A.toEquivariantModel) hIndep57 (polar_of_firstMoment_eq_zero hx) i0 hXAddZero hxL (ImportedChain.fixedByStabilizer_zero L) hy hy').2.2
  simpa only [zero_box, box_zero] using h

theorem boxAdd_right_comm_of_indep {Γ Δ : Type} {L : SampleDomain → Γ} {L' : SampleDomain → Δ} (hIndep57 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.mean2 = 0) (hx' : x'.mean2 = 0) (hxL : Invariant2 L x) (hXPrimeL : Invariant2 L x') (hy : Invariant2 L' y) :
    (x ⊞₂ y) ⊞₂ x' = (x ⊞₂ x') ⊞₂ y := by
  have hBoxPolar3 : InFixedPolar (x ⊞₂ x') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx, hx']; ring)
  have h := (indep_product_formulas (W := w.A.toEquivariantModel) hIndep57 (polar_of_firstMoment_eq_zero hx) (polar_of_firstMoment_eq_zero hx') hBoxPolar3 hxL hXPrimeL hy
    (ImportedChain.fixedByStabilizer_zero L')).2.2
  simpa only [box_zero] using h

theorem dist_boxAdd_right_cancel {Γ Δ : Type} {L : SampleDomain → Γ} {L' : SampleDomain → Δ} (hIndep57 : Indep L L')
    {x x' y : w.A.M.F} (hx : x.mean2 = 0) (hx' : x'.mean2 = 0) (hxL : Invariant2 L x) (hXPrimeL : Invariant2 L x') (hy : Invariant2 L' y) :
    dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' := by
  have hBoxPolar3 : InFixedPolar (x ⊞₂ x') := polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx, hx']; ring)
  have h := (indep_product_formulas (W := w.A.toEquivariantModel) hIndep57 (polar_of_firstMoment_eq_zero hx) (polar_of_firstMoment_eq_zero hx') hBoxPolar3 hxL hXPrimeL hy hy).1
  rw [dist_self] at h
  have h2 : dist (x ⊞₂ y) (x' ⊞₂ y) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 h2

end ZetaTheory.WindowReplacement
