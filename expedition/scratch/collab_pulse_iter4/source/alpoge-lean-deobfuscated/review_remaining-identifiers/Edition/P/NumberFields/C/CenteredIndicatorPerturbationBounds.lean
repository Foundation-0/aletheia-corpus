/- Reading edition
Shows that centering respects filtration addition and bounds the norm increase from adding
a scaled indicator, then combines the resulting error estimates.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationMomentsAndIndicators
import P.Auxiliary.F.FiltrationJointMeasureMarginals
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem centered_add_centered4 {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) :
    u.centerByFirstMoment ⊞₂ v.centerByFirstMoment = (u ⊞₂ v).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem centered_norm_add_indicator_le {A : LocalExpansionData} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    norm2 (y ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).centerByFirstMoment ≤ norm2 y.centerByFirstMoment + k := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have h₁ : norm2 (Filtration2.indicator2 T) ≤ 1 := by
    have h₂ := (Filtration2.val_le_total T).trans_eq hm
    rw [← Filtration2.norm_indicator_sq] at h₂
    nlinarith [normOf_nonneg (Filtration2.indicator2 T)]
  have h₃ := (Filtration2.norm_centerByFirstMoment_le hm (Filtration2.indicator2 T)).trans h₁
  rw [← centered_add_centered4, Filtration2.centerByFirstMoment_smul]
  have h₄ : norm2 (y.centerByFirstMoment ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).centerByFirstMoment) ≤
      norm2 y.centerByFirstMoment + norm2 ((k : ℝ≥0) • (Filtration2.indicator2 T).centerByFirstMoment) := by
    simpa [MetricCone.norm2] using MetricCone.dist_box_le_add_dist y.centerByFirstMoment ((k : ℝ≥0) • (Filtration2.indicator2 T).centerByFirstMoment) 0 0
  rw [normOf_smul, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith

private theorem error_sum_le_mul_inv_log_pow_three {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) (k hxPolar ny : ℝ)
    (hk₁ : K.invLogPow 4 ≤ k) (hk₂ : k ≤ 2 * K.invLogPow 4) (hnx : hxPolar ≤ K.Q * K.lam) (hny : ny ≤ hxPolar + k) :
    K.invLogPow 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.invLogPow 60 + k / (K.Q : ℝ) ^ 15 + K.S.translateWitt) + K.invLogPow 40 +
      2 * K.invLogPow 9 * K.lam + k ^ 2 / 2 + K.invLogPow 10 * (2 * hxPolar + k) + 1 / (K.Q : ℝ) ^ 60 ≤
        k * K.invLogPow 3 := by
  have hKAux := hK.eventually_lam_pos
  have hKNonneg : 0 ≤ k := (hK.errorBound_pos 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.invLogPow 60 = K.invLogPow 49 := hK.Q_pow_mul_invLogPow rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.invLogPow 19 = K.invLogPow 8 := hK.Q_pow_mul_invLogPow rfl
  have hKDivPowBound : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.invLogPow 19 := by
    rw [div_le_iff₀ (hK.prime_pow_real_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.invLogPow 19 = K.invLogPow 4 := hK.Q_pow_mul_invLogPow rfl
    linarith
  have hLamMulTrBound : K.lam * K.S.translateWitt ≤ K.invLogPow 60 :=
    calc K.lam * K.S.translateWitt ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hKAux.le
      _ = K.invLogPow 60 := by rw [ValueContext.Admissible6.invLogPow_eq]; ring
  have f1 := mul_le_mul_of_nonneg_left hKDivPowBound (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left hLamMulTrBound (hK.prime_pow_real_pos 11).le
  have hScaledInvLogPowEq : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.invLogPow 19) = 2 * K.lam * K.invLogPow 8 := by rw [← e2]; ring
  have hScaledSumExpand : (K.Q : ℝ) ^ 11 * K.lam * (K.invLogPow 60 + k / (K.Q : ℝ) ^ 15 + K.S.translateWitt) =
      K.lam * ((K.Q : ℝ) ^ 11 * K.invLogPow 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.translateWitt) := by ring
  have hInvLogTenNonneg := (hK.errorBound_pos 10).le
  have a1 := mul_le_mul_of_nonneg_left hny hInvLogTenNonneg
  have a2 := mul_le_mul_of_nonneg_left hnx hInvLogTenNonneg
  have hQMulInvLogTen : (K.Q : ℝ) * K.invLogPow 10 = K.invLogPow 9 := hK.q_mul_invLogPow_succ 9
  have a3 : K.invLogPow 10 * (K.Q * K.lam) = K.invLogPow 9 * K.lam := by rw [← hQMulInvLogTen]; ring
  have hKMulBound := mul_le_mul_of_nonneg_left hk₂ hKNonneg
  have hInvPowLeInvLogPow : 1 / (K.Q : ℝ) ^ 60 ≤ K.invLogPow 60 := by
    rw [ValueContext.Admissible6.invLogPow_eq]; gcongr; exact hK.eventually_one_le_lam
  have c1 := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 3 < 4 by norm_num)) hKNonneg
  have c2 := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 3 < 10 by norm_num)) hKNonneg
  have hLamInvLogNineLeEight := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 8 < 9 by norm_num)) hKAux.le
  have hLamInvLogEightLeSeven := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 7 < 8 by norm_num)) hKAux.le
  have hLamInvLogFortyNineLeSeven := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 7 < 49 by norm_num)) hKAux.le
  have hInvLogFortyLeSeven := hK.hundred_mul_invLogPow_le (show 7 < 40 by norm_num)
  have hInvLogFortyNineLeSeven := hK.hundred_mul_invLogPow_le (show 7 < 49 by norm_num)
  have hInvLogSixtyLeSeven := hK.hundred_mul_invLogPow_le (show 7 < 60 by norm_num)
  have hInvLogLeLamMul : K.invLogPow 7 ≤ K.lam * K.invLogPow 7 := le_mul_of_one_le_left (hK.errorBound_pos 7).le hK.eventually_one_le_lam
  have p1 : K.invLogPow 4 * K.invLogPow 3 = K.invLogPow 7 * K.lam := ValueContext.Admissible6.invLogPow_mul_invLogPow 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.errorBound_pos 3).le
  have hLamInvLogSevenNonneg : 0 ≤ K.lam * K.invLogPow 7 := mul_nonneg hKAux.le (hK.errorBound_pos 7).le
  rw [hScaledSumExpand, e1]
  linarith

theorem indicator_perturbation_of_inputs : gramUpperBoundReduction := by
  intro hPowAux hMk hRBound hScale hJointNondeg A n ι _ _ K dep τ a hK hS V ω p x hω hp hCountSlice hx hAtomCount
  have hM := hMk K hK
  have hR := hRBound K hK a.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hPowForFamily := hPowAux K.S a.F
  obtain ⟨-, hrp, -, hnx, hRepAux⟩ := V.rep 0 (fun β => ω (G.SignedDigitExpansion.slot β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.SignedDigitExpansion.slot β))
  generalize V.x 0 (fun β => ω (G.SignedDigitExpansion.slot β)) = y at hrp hnx hRepAux hfin ⊢
  obtain ⟨scaleWitness, hScaleSpec, hScaleBound⟩ := hScale a hK hS V x hx hAtomCount
  generalize x.eval V.val = T at scaleWitness hScaleSpec hScaleBound ⊢
  obtain ⟨hk₁, hk₂, hk₀, hCeilBound⟩ := hK.ceil_invLogPow_bounds
  generalize ⌈K.invLogPow 4⌉₊ = k at hk₁ hk₂ hk₀ hCeilBound
  have hOneLeQPowTen : 1 ≤ K.Q ^ 10 := hK.one_le_Q_pow 10
  have hYRep : K.HasScaledBounds 1 y := hrp.1
  have hYActiveKeysBounded : K.S.ActiveKeysBounded y := hM.regular7 _ (hM.mid 1 y hYRep hOneLeQPowTen)
  have hind := hM.ind k T y scaleWitness hScaleSpec hCeilBound hYRep
  have hScaledActiveKeysBounded : K.S.ActiveKeysBounded ((k : ℝ≥0) • Filtration2.indicator2 T) := hM.regular7 _ hind.1
  have hYEstimate : K.WittRepresentable a.F (K.indexedBlockRow (IsPlaneNorm dep)) (G.wt dep 0 fun β => ω (G.SignedDigitExpansion.slot β)) y (K.invLogPow 50) 10
      (K.Q ^ 10) :=
    hR.mono _ y _ _ _ _ _ _ hrp (hK.errorBound_antitone (by norm_num : 50 ≤ 60)) (by norm_num) hOneLeQPowTen
  obtain ⟨hdist, hb⟩ := hCountSlice y hYEstimate
  have hπ : 0 ≤ K.π := hK.piBound2.1.le
  have hμ := hK.mu_nonneg
  have hYMonoBound := hPowForFamily.mono y _ _ _ (K.invLogPow 60) (10 * K.π) K.μ (hR.shift_compat _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hKDivPowMonoBound := hPowForFamily.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hScaleBound k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.levelBounds3 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.hundred_mul_pow_le_pow (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.one_le_lam_pow 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.one_le_lam_pow 20) hK.levelBounds3.1
    linarith [hK.levelBounds3.2.1]
  have hQPowTenMonoBound := hPowForFamily.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hPowForFamily.box y _ _ _ _ _ _ hYMonoBound hKDivPowMonoBound hYActiveKeysBounded hScaledActiveKeysBounded) le_rfl le_rfl hm
  have he0 : 0 ≤ K.invLogPow 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.translateWitt :=
    add_nonneg (add_nonneg (hK.errorBound_pos 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hQPowTenMonoBound
  have hKLeWidth : k ≤ K.S.depth5 :=
    hCeilBound.trans ((Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 200)).trans hK.low.1)
  have hJointNondegAtY := hJointNondeg K.S.c₀ K.J (K.invLogPow 10) _ _ a.q a.Λ p y T K.S.depth5 k K.S.additionLawsExistIff.twist K.S.one_le hKLeWidth hfin
    hYActiveKeysBounded.2.1 scaleWitness a.volume3 hp hK.j_pos.le (hK.errorBound_pos 10).le hdist (hb y) htop hRepAux
  have hC : K.S.c₀ * (K.S.depth5 : ℝ) * Real.log (2 * K.S.depth5) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.depth5 := by exact_mod_cast K.S.one_le
    have hLogTwiceWidthLe : Real.log (2 * K.S.depth5) ≤ 2 * K.S.depth5 :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.depth5 : ℝ) * Real.log (2 * K.S.depth5) ≤ K.S.c₀ * K.S.depth5 * (2 * K.S.depth5) :=
          mul_le_mul_of_nonneg_left hLogTwiceWidthLe (mul_nonneg K.S.additionLawsExistIff.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.depth5 : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.sizeLogCost
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (error_sum_le_mul_inv_log_pow_three hK k _ _ hk₁ hk₂ hnx
    (centered_norm_add_indicator_le y T k)) hK.j_pos.le
  have hCastKPos : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hCastKPos
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
