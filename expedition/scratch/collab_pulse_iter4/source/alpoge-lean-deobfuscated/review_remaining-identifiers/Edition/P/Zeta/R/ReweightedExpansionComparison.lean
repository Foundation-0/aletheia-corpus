/- Reading edition
Combines scaled modulus bounds, box cardinality estimates, and entropy error monotonicity
to control a comparison involving a reweighted expansion pullback.
-/

module

public import P.Zeta.A.ActionReweightingAndCarryDefinitions
public import P.Zeta.I.IteratedReverseCarryCorrection
public import P.Zeta.E.EntropyAndNinthRootScaleBounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

private theorem scaled_modulus_le_twice {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ) {a : ℕ} (ha : a ≤ 2) (Q : σ → ℕ) (α : σ) :
    e.scaledModuli a Q α ≤ 2 * Q α := by
  unfold PairDecomposition.scaledModuli
  rcases e.symm α with ⟨π, i⟩ | i
  · simp only
    split_ifs
    · exact Nat.mul_le_mul_right _ ha
    · exact (Nat.div_le_self _ _).trans (by omega)
  · simp only
    omega

private theorem log_card_box_le_card_mul {σ : Type} [Fintype σ] [DecidableEq σ] (M : σ → ℕ) [∀ α, NeZero (M α)] (C : ℝ)
    (hC : ∀ α, Real.log (M α) ≤ C) : Real.log (Fintype.card (Box M)) ≤ Fintype.card σ * C := by
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod]
  · calc ∑ α, Real.log (Fintype.card (ZMod (M α)) : ℕ) = ∑ α, Real.log (M α) := by simp [ZMod.card]
      _ ≤ ∑ _α : σ, C := Finset.sum_le_sum fun α _ => hC α
      _ = Fintype.card σ * C := by simp
  · intro α _
    simp [ZMod.card, NeZero.ne]

private theorem entropy_error_mono_on_half {x x' T : ℝ} (h0 : 0 ≤ x) (h : x ≤ x') (h' : x' ≤ 1 / 2) (hT : 0 ≤ T) :
    entropyScale x T ≤ entropyScale x' T := by
  unfold entropyScale
  apply Real.sqrt_le_sqrt
  have hb := Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans h, by linarith⟩ h
  nlinarith


theorem reweighted_expansion_action_bound {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] {e : PairDecomposition Pl Rest σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a q) (hCompatible5 : e.AdmissibleScale a Q) (hALeTwo2 : a ≤ 2)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (hOneLeHn3 : 1 ≤ Hn) (hGapBound4 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (hIndexJ : 4 ≤ J)
    (hQGrowth : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hLogQBound4 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α)) (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) (Z : StructuralData w (Box q)) :
    Le (fun b c => translateSlot e 1 (fun π => -reverseCarry e a b c π) b)
      (reweight 1 e.nonLowerPart (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
      (reweight 1 e.nonLowerPart (reweight 1 (e.rescalingCarryClass a wi) (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z)))
      (PrimePowerApproximation.lowDigitSum sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  have hOneLeA : 1 ≤ a := ha.1
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hTLePowTen : sc.T ≤ sc.T ^ 10 := le_self_pow₀ hOneLeT (by norm_num)
  refine ⟨fun d => ?_, fun A X hIndep => ?_⟩
  · refine Function.bijective_iff_has_inverse.mpr
      ⟨fun b => translateSlot e 1 (fun π => reverseCarry e a b d π) b, fun b => ?_, fun b => ?_⟩
    · simp only [reverse_carry_translate_lo, SingleLowerShift.translate_lo_translate_lo]
      convert SingleLowerShift.translate_lo_zero e b using 2
      funext π
      simp
    · simp only [reverse_carry_translate_lo, SingleLowerShift.translate_lo_translate_lo]
      convert SingleLowerShift.translate_lo_zero e b using 2
      funext π
      simp
  ·
    have hTenLe : ∀ π, sc.T ^ 10 ≤ (e.scaledModuli a Q (e.lo π) : ℝ) := by
      intro π
      have hq : e.scaledModuli a Q (e.lo π) = Q (e.lo π) / a := by simp [PairDecomposition.scaledModuli, SingleLowerShift.symm_lo]
      have haq : a ≤ q (e.lo π) := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (ha.2 π)
      have ha0 : (0 : ℝ) < a := by exact_mod_cast hOneLeA
      rw [hq, Nat.cast_div (hCompatible5.2 π) ha0.ne', le_div_iff₀ ha0]
      have h1 := hQ (e.lo π)
      have h2 : (a : ℝ) ≤ q (e.lo π) := by exact_mod_cast haq
      nlinarith
    have hFourLe : ∀ π, 4 ≤ e.scaledModuli a Q (e.lo π) := by
      intro π
      have : (4 : ℝ) ≤ e.scaledModuli a Q (e.lo π) := by linarith [hTenLe π]
      exact_mod_cast this
    have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
    have hTauNonneg : 0 ≤ sc.τ := sc.tauPos.le
    have hx' : 2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ ≤ 1 / 2 := by
      have hi : (sc.T ^ 10)⁻¹ ≤ 1 / 100 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) (by linarith)
      have hEDivT : sc.e / sc.T ≤ 1 / 100 := by
        have h1 : sc.e ≤ 1 / sc.T := sc.power_bound
        have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
        exact (div_le_self he0 hOneLeT).trans (h1.trans h2)
      have hτ : sc.τ ≤ 1 / 100 :=
        sc.tauBound2.trans ((pow_le_of_le_one (by positivity) (hEDivT.trans (by norm_num)) (by norm_num)).trans hEDivT)
      linarith
    have hδ : ∀ π, 50 * sc.e + 20 * entropyScale (2 * (1 / (e.scaledModuli a Q (e.lo π) : ℝ)) + 2 * sc.τ) sc.T ≤
        50 * sc.e + 20 * entropyScale (2 * (sc.T ^ 10)⁻¹ + 2 * sc.τ) sc.T := by
      intro π
      have hTTenPos : (0 : ℝ) < sc.T ^ 10 := by positivity
      have hinv : 1 / (e.scaledModuli a Q (e.lo π) : ℝ) ≤ (sc.T ^ 10)⁻¹ := by
        rw [one_div]; exact inv_anti₀ hTTenPos (hTenLe π)
      have := entropy_error_mono_on_half (x := 2 * (1 / (e.scaledModuli a Q (e.lo π) : ℝ)) + 2 * sc.τ) (by positivity)
        (by linarith) hx' hTPos.le (T := sc.T)
      linarith
    obtain ⟨y, hy0, hFiftyOneLe, hNinthPower, hMean, -⟩ := exists_ninth_root_scale_two sc hT
    have hCardLeY : (Fintype.card σ : ℝ) ≤ y := hσ.trans hMean
    have hLogTwoQ : ∀ α, Real.log (2 * Q α : ℕ) ≤ 1 + y := by
      intro α
      have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      push_cast
      rw [Real.log_mul (by norm_num) hQPos.ne']
      have hLogTwoLeOne : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      linarith [hLogQBound4 α]
    have hqLeQ : ∀ α, q α ≤ Q α := by
      intro α
      have h1 := hQ α
      have h2 : (q α : ℝ) ≤ Q α := by nlinarith [(Nat.cast_nonneg (q α) : (0 : ℝ) ≤ q α)]
      exact_mod_cast h2
    have hLogPLe : ∀ (P : σ → ℕ) [∀ α, NeZero (P α)], (∀ α, P α ≤ 2 * Q α) → ∀ α, Real.log (P α) ≤ 1 + y := by
      intro P _ hP α
      refine le_trans (Real.log_le_log ?_ ?_) (hLogTwoQ α)
      · exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      · exact_mod_cast hP α
    have hH : H (pair2 (fun o => e.nonLowerPart (A o)) (fun o => e.nonLowerPart (X o))) ≤ sc.G := by
      have hloc : Loc (pair2 (fun o => e.nonLowerPart (A o)) (fun o => e.nonLowerPart (X o))) :=
        FiniteProbability.loc_comp_binary hIndep.1 hIndep.1 (fun c _ => (e.nonLowerPart c.1, e.nonLowerPart c.2))
      refine (entropy_le_log_card hloc).trans ?_
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := log_card_box_le_card_mul (e.scaledModuli a Q) (1 + y) (hLogPLe _ (fun α => scaled_modulus_le_twice e hALeTwo2 Q α))
      have h2 := log_card_box_le_card_mul (e.scaledModuli a q) (1 + y)
        (hLogPLe _ (fun α => (scaled_modulus_le_twice e hALeTwo2 q α).trans (by have := hqLeQ α; omega)))
      have hyT : 4 * y ^ 2 ≤ sc.T := by
        have hy1 : (1 : ℝ) ≤ y := by linarith
        have hYLeSeven : y ≤ y ^ 7 := le_self_pow₀ hy1 (by norm_num)
        have hPowNineSplit : y ^ 9 = y ^ 2 * y ^ 7 := by ring
        rw [← hNinthPower, hPowNineSplit]
        have hy2 : (0 : ℝ) ≤ y ^ 2 := by positivity
        nlinarith
      have hc0 : (0 : ℝ) ≤ Fintype.card σ := by positivity
      nlinarith [sc.threshold_le_half]
    obtain ⟨-, hd⟩ := reverse_correction_nondeg_and_dist_le e J' (reweight 1 (e.rescalingCarryClass a wi) (comap2 (e.ex a wi) (e.ex_balanced ha wi) Z)) hOneLeA
      (A := A) (X := X) hIndep hFourLe hδ hH Finset.univ
    have hFunEq : (fun o => correctReverseCarries e a Finset.univ (A o) (X o)) =
        fun o => translateSlot e 1 (fun π => -reverseCarry e a (A o) (X o) π) (A o) :=
      funext fun o => correct_reverse_carries_univ e a (A o) (X o)
    rw [hFunEq, Finset.card_univ] at hd
    have hPl : Fintype.card Pl ≤ Fintype.card σ :=
      Fintype.card_le_of_injective (fun π => e.lo π) (fun _ _ h => SingleLowerShift.eq_of_lo_eq e h)
    exact hd.trans (accumulated_error_le_low_digit_sum_mul_sqrt sc hT hPl Fintype.card_pos hσ)

end ZetaTheory.WeightedStepFiberCompatibility.ScaledBoxTransfer
