/- Reading edition
Proves explicit real-power inequalities for large T and uses them to estimate the norm of
the pushed-forward box approximants within a small power of T.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.G.GridLiftWindowEstimate
public import P.Zeta.N.NormAsymptoticsBound
public import P.Zeta.W.WindowIndicatorFamilyProperties
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.I.IndependentFixedBoxAssociativity
public import P.Zeta.I.IndependentSumGram

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.NormAsymptotics

theorem four_hundred_le_rpow {T x : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) : 400 ≤ T ^ x := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le hOneLeT5 hx
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h3] at h2
  linarith

theorem rpow_error_le_smaller_rpow {T Θ e b : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hΘ : 100 ≤ Θ) (hThetaPowLe22 : Θ ^ 6000 ≤ T)
    (he0 : 0 ≤ e) (he : e ≤ T ^ (-20 : ℝ)) (hNonneg6 : 0 ≤ b)
    (hb : b ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * T ^ (1 / 1000 : ℝ) + 2) :
    T ^ (-((1 / 3 : ℝ) ^ 5)) * (2 * b + 3) + Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le one_pos hOneLeT5
  have hRpowPow : ∀ k : ℕ, (T ^ (1 / 6000 : ℝ)) ^ k = T ^ ((k : ℝ) / 6000) := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    congr 1
    ring
  set u := T ^ (1 / 6000 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos4 _
  have hThetaLeU : Θ ≤ u := by
    have h := Real.rpow_le_rpow (by positivity) hThetaPowLe22 (by norm_num : (0 : ℝ) ≤ 1 / 6000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      show ((6000 : ℕ) : ℝ) * (1 / 6000) = 1 by norm_num, Real.rpow_one] at h
  have hU100 : 100 ≤ u := le_trans hΘ hThetaLeU
  have hTPowEq : T ^ (1 / 1000 : ℝ) = u ^ 6 := by
    rw [hRpowPow]
    norm_num
  have a1 : Θ ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by linarith) hThetaLeU 8
  have a2 : Θ * (Θ + 1) ≤ 2 * u ^ 2 := by nlinarith
  have a3 : Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 8 := by
    have := mul_le_mul_of_nonneg_right a2 (by positivity : (0 : ℝ) ≤ u ^ 6)
    calc Θ * (Θ + 1) * u ^ 6 ≤ 2 * u ^ 2 * u ^ 6 := this
      _ = 2 * u ^ 8 := by ring
  have hU8Ge : (100 : ℝ) ^ 8 ≤ u ^ 8 := pow_le_pow_left₀ (by norm_num) hU100 8
  have hb' : b ^ 2 ≤ (2 * u ^ 4) ^ 2 := by
    rw [hTPowEq] at hb
    nlinarith
  have hb2 : b ≤ 2 * u ^ 4 := (pow_le_pow_iff_left₀ hNonneg6 (by positivity) (by norm_num)).1 hb'
  have hU4Ge : (100 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hU100 4
  have hLinLeU5 : 2 * b + 3 ≤ u ^ 5 := by
    have : u ^ 5 = u * u ^ 4 := by ring
    rw [this]
    nlinarith
  have h5 : u ^ 5 = T ^ ((5 : ℝ) / 6000) := by
    rw [hRpowPow]
    norm_num
  have hNegThirdPowEq : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  have hNegPowEq : -((1 / 3 : ℝ) ^ 6) = -(1 / 729) := by norm_num
  rw [hNegThirdPowEq, hNegPowEq]
  have t1 : T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-(1 / 243) + 5 / 6000 : ℝ) * T ^ ((2 / 729 - 1 / 1200) : ℝ) := by
      rw [← Real.rpow_add hTPos4]
      congr 1
      ring
    have hBig : 400 ≤ T ^ ((2 / 729 - 1 / 1200) : ℝ) := four_hundred_le_rpow hT (by norm_num)
    have hpos : 0 ≤ T ^ (-(1 / 243) + 5 / 6000 : ℝ) := (Real.rpow_pos_of_pos hTPos4 _).le
    calc T ^ (-(1 / 243) : ℝ) * (2 * b + 3) ≤ T ^ (-(1 / 243) : ℝ) * u ^ 5 :=
          mul_le_mul_of_nonneg_left hLinLeU5 (Real.rpow_pos_of_pos hTPos4 _).le
      _ = T ^ (-(1 / 243) + 5 / 6000 : ℝ) := by rw [h5, ← Real.rpow_add hTPos4]
      _ ≤ T ^ (-(1 / 729) : ℝ) / 400 := by
          rw [hsplit, le_div_iff₀ (by norm_num)]
          nlinarith
  have t2 : Θ * (Θ + 1) * (100 * e * T) ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
    have hu2 : u ^ 2 ≤ T := by
      rw [hRpowPow]
      calc T ^ ((2 : ℕ) / 6000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
        _ = T := Real.rpow_one T
    have hETCubeLe : e * T ^ 3 ≤ 1 := by
      have h1 : T ^ (-20 : ℝ) ≤ T ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      have h2 : T ^ (-3 : ℝ) * T ^ 3 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hTPos4]
        norm_num
      have h3 : e * T ^ 3 ≤ T ^ (-3 : ℝ) * T ^ 3 :=
        mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      linarith
    have hsplit : T ^ (-(1 / 729) : ℝ) = T ^ (-1 : ℝ) * T ^ ((728 / 729) : ℝ) := by
      rw [← Real.rpow_add hTPos4]
      congr 1
      ring
    have hBig : 400 ≤ T ^ ((728 / 729) : ℝ) := four_hundred_le_rpow hT (by norm_num)
    have hinv : T ^ (-1 : ℝ) * T = 1 := by
      rw [Real.rpow_neg_one]
      exact inv_mul_cancel₀ hTPos4.ne'
    have hm1 : 0 ≤ T ^ (-1 : ℝ) := (Real.rpow_pos_of_pos hTPos4 _).le
    have hProdLe : Θ * (Θ + 1) * (100 * e * T) ≤ 2 * T * (100 * e * T) :=
      mul_le_mul_of_nonneg_right (a2.trans (by linarith)) (by positivity)
    have hProdEq : 2 * T * (100 * e * T) * T = 200 * (e * T ^ 3) := by ring
    have hProdLeInv : 2 * T * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := by
      have : 2 * T * (100 * e * T) * T ≤ 200 * T ^ (-1 : ℝ) * T := by
        rw [hProdEq, mul_assoc, hinv]
        linarith
      exact le_of_mul_le_mul_right this hTPos4
    calc Θ * (Θ + 1) * (100 * e * T) ≤ 200 * T ^ (-1 : ℝ) := hProdLe.trans hProdLeInv
      _ ≤ T ^ (-(1 / 729) : ℝ) / 2 := by
          rw [hsplit]
          have := mul_le_mul_of_nonneg_left hBig hm1
          linarith
  have hpos : 0 ≤ T ^ (-(1 / 729) : ℝ) := (Real.rpow_pos_of_pos hTPos4 _).le
  calc _ ≤ T ^ (-(1 / 729) : ℝ) / 400 + T ^ (-(1 / 729) : ℝ) / 2 := add_le_add t1 t2
    _ ≤ _ := by linarith

end ZetaTheory.Filter.NormAsymptotics

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem pushForward_norm_estimate (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), 𝓔.Nonempty → Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
      |TransferCertificate.familyNorm (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData) ^ 2 -
          ∑ α : CoordIndex2 κ m, crossEnergy sc.n (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α)| ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  classical
  obtain ⟨boundedCoords, cs, hs⟩ := exists_grid_lift_window_estimate hH
  obtain ⟨squareSite, cf, hf⟩ := NormAsymptotics.exists_norm_asymptotic_bound hH
  refine ⟨boundedCoords + squareSite, cs + cf + 6000, ?_⟩
  intro w sc g hE ε Θ r κ m N hNBound ϖ i₀ kl logTwoSteps hS 𝓔 hPowNeZero hinj radius9 hMemRange hLogBound Q hQNonneg hQLower hQBound J
  have hSCs := hS.mono (C' := boundedCoords) (c' := cs) (by omega) (by omega)
  have hSCf := hS.mono (C' := squareSite) (c' := cf) (by omega) (by omega)
  have hECs := hE.mono (c' := cs) (by omega)
  have hECf := hE.mono (c' := cf) (by omega)
  have hQs : ∀ i, radius9 * sc.T ^ cs ≤ Q i := fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)
  have hQf : ∀ i, radius9 * sc.T ^ cf ≤ Q i := fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)
  obtain ⟨e0, he0⟩ := hPowNeZero
  haveI : Nonempty (weightedSimplex 𝓔 N) := ⟨(⟨e0, he0⟩, 0)⟩
  obtain ⟨U, hU, -⟩ := exists_nondegenerate_indep (ResidueBox (κ := κ) Q × weightedSimplex 𝓔 N) (FiniteProbability.loc_const ())
  set B' : SampleDomain → ResidueBox (κ := κ) Q := fun o => (U o).1 with hBPrimeDef2
  set X : SampleDomain → weightedSimplex 𝓔 N := fun o => (U o).2 with hXDef3
  have hBX : Uniform2 (pair2 B' X) := hU
  have hB' : Uniform2 B' := (nondegenerate_pair_iff.1 hBX).1
  have hX : Uniform2 X := (nondegenerate_pair_iff.1 hBX).2.1
  have hind : Indep B' X := (nondegenerate_pair_iff.1 hBX).2.2
  set y := pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData with hYDef4
  set a := y.Y X with haDef3
  set f := partitionValue w.A.toEquivariantModel B' with hfDef2
  set stepData : SampleDomain → ResidueBox (κ := κ) Q := fun o => shiftModVector 1 (B' o) (X o) with hWittIndexDef
  set b := (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y stepData with hbDef3
  have hNormEq : TransferCertificate.familyNorm y = norm2 a := TransferCertificate.unselectedFactor_eq_normFromZero y X hX
  have hNondeg : Uniform2 stepData := TransferCertificate.nondegenerate_comp_balanced shiftModVector_balanced (pair2 B' X) hBX
  have hGramZero : pairing2 a f = 0 :=
    PrimePowerApproximation.ProductInterpolation.gram_eq_zero_of_indep_of_in_fixed_polar hind.symm (polar_of_firstMoment_eq_zero (y.mean X hX)) (y.fix X hX) (partitionElement_fixedByStabilizer hB'.1)
  have hsInst := hs w sc g hECs ε Θ r κ m N ϖ i₀ kl logTwoSteps hSCs 𝓔 hinj radius9 hMemRange hLogBound Q hQs hQBound J B' X hBX
  have hfInst := hf w sc g hECf ε Θ r κ m N ϖ i₀ kl logTwoSteps hSCf 𝓔 hinj radius9 hMemRange hLogBound Q hQf hQBound J B' X hBX
  have hBc := (nondegenerate_family_iff (E := fun α ω => stepData ω α)).1 hNondeg
  have hMemCoord : ∀ α, (J α).Y (fun o => stepData o α) ∈ stabilizerSlice w.A (fun o => stepData o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm2 b ^ 2 = ∑ α, norm2 ((J α).Y fun o => stepData o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hMemCoord hMemCoord
  have hTLarge : (10 : ℝ) ^ 5000 ≤ sc.T := hE.prime_power_scale_of_bounds.1
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hTLarge
  have hΘ := hS.theta_ge_hundred
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.mLeR) hS.r_le
  have hKappaLe : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hS.kappaLe (by linarith) (by positivity) (by linarith)
  have hScaleNonneg : 0 ≤ 100 * sc.e * sc.T := mul_nonneg (mul_nonneg (by norm_num) sc.tPowInvPos.le) hTPos4.le
  set G := ∑ α : CoordIndex2 κ m, crossEnergy sc.n (windowIndicatorSum g i₀ kl logTwoSteps α) (windowIndicatorSum g i₀ kl logTwoSteps α) with hStepDef
  have hAbsDiffLe : |norm2 b ^ 2 - G| ≤ Θ * (Θ + 1) * (100 * sc.e * sc.T) := by
    rw [P, hStepDef, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun α _ => (J α).normSq_sub_crossEnergy_le w (hBc.1 α)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right hKappaLe hScaleNonneg
  have hNormLe : norm2 b ≤ Θ ^ 4 := WindowIndicatorFamilies.window_family_transfer_bound hE.prime_power_scale_of_bounds hS J stepData hNondeg
  have hf2 : norm2 f ^ 2 ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hB'.1
    rw [Uniform2.H hB', Fintype.card_pi] at h1
    simp only [ZMod.card] at h1
    rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))] at h1
    rw [h1]
    have ht : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
    calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 :=
          Finset.sum_le_sum fun α _ => hQBound α.2
      _ = (κ * (m + 1) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          ring
      _ ≤ Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) := by
          have h2 := mul_le_mul_of_nonneg_right hKappaLe ht
          have h3 : (0 : ℝ) ≤ κ * (m + 1) := by positivity
          nlinarith
  have hLowDigitSumLeOne3 : PrimePowerApproximation.lowDigitSum sc 5 ≤ 1 := scaled_error_le_one sc 5
  have hLowDigitSumNonneg3 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := errNonneg sc 5
  have hA2 : norm2 (a ⊞₂ f) ^ 2 = norm2 a ^ 2 + norm2 f ^ 2 := by
    rw [normOf_box_sq, hGramZero]
    ring
  have hNormSqExpand : norm2 (b ⊞₂ f) ^ 2 = norm2 b ^ 2 + norm2 f ^ 2 + 2 * pairing2 b f := normOf_box_sq b f
  have hd : |norm2 (a ⊞₂ f) - norm2 (b ⊞₂ f)| ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    show |dist (a ⊞₂ f) 0 - dist (b ⊞₂ f) 0| ≤ PrimePowerApproximation.lowDigitSum sc 5
    exact (abs_dist_sub_le _ _ 0).trans hsInst
  set A := norm2 (a ⊞₂ f) with hADef3
  set sumNorm := norm2 (b ⊞₂ f) with hBDef3
  have hANonneg : 0 ≤ A := normOf_nonneg _
  have hBNonneg2 : 0 ≤ sumNorm := normOf_nonneg _
  have hAB : |A ^ 2 - sumNorm ^ 2| ≤ PrimePowerApproximation.lowDigitSum sc 5 * (2 * sumNorm + 1) := by
    have h1 : A ^ 2 - sumNorm ^ 2 = (A - sumNorm) * (A + sumNorm) := by ring
    have hALe : A ≤ sumNorm + PrimePowerApproximation.lowDigitSum sc 5 := by linarith [(abs_le.1 hd).2]
    rw [h1, abs_mul, abs_of_nonneg (by linarith : 0 ≤ A + sumNorm)]
    calc |A - sumNorm| * (A + sumNorm) ≤ PrimePowerApproximation.lowDigitSum sc 5 * (A + sumNorm) := mul_le_mul_of_nonneg_right hd (by linarith)
      _ ≤ PrimePowerApproximation.lowDigitSum sc 5 * (2 * sumNorm + 1) := mul_le_mul_of_nonneg_left (by linarith) hLowDigitSumNonneg3
  have hBSqBound : sumNorm ^ 2 ≤ Θ ^ 8 + Θ * (Θ + 1) * sc.T ^ (1 / 1000 : ℝ) + 2 := by
    rw [hNormSqExpand]
    have h1 : norm2 b ^ 2 ≤ Θ ^ 8 :=
      calc norm2 b ^ 2 ≤ (Θ ^ 4) ^ 2 := pow_le_pow_left₀ (normOf_nonneg b) hNormLe 2
        _ = Θ ^ 8 := by ring
    have h2 : pairing2 b f ≤ 1 := le_trans (le_abs_self _) (hfInst.trans hLowDigitSumLeOne3)
    linarith
  have hThetaPowLe22 : Θ ^ 6000 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 6000 ≤ cs + cf + 6000)) hS.baseLe2
  have hEstimate := NormAsymptotics.rpow_error_le_smaller_rpow hTLarge hΘ hThetaPowLe22 sc.tPowInvPos.le hE.prime_power_scale_of_bounds.2.2 hBNonneg2 hBSqBound
  have key : norm2 a ^ 2 - G = (A ^ 2 - sumNorm ^ 2) + 2 * pairing2 b f + (norm2 b ^ 2 - G) := by
    rw [hA2, hNormSqExpand]
    ring
  rw [hNormEq, key]
  have h3 := abs_add_three (A ^ 2 - sumNorm ^ 2) (2 * pairing2 b f) (norm2 b ^ 2 - G)
  rw [abs_mul, abs_two] at h3
  have h4 : PrimePowerApproximation.lowDigitSum sc 6 = sc.T ^ (-((1 / 3 : ℝ) ^ 6)) := rfl
  have h5 : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  rw [h4]
  rw [h5] at hAB hfInst
  nlinarith

end ZetaTheory.Filter
