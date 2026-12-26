/- Reading edition
Under a band approximant hypothesis, proves a distance estimate for projected families
built from grid points and residual shifts when the auxiliary modulus is small relative to
N.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectedRefinementGram
public import P.Zeta.C.CutProjectionNormGramBound
public import P.Zeta.P.ProjectedFamilyNormBound
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.C.CarryCounting
public import P.Zeta.G.GradedFamilyChartAveraging

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.SmallShift

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

set_option maxHeartbeats 800000 in
theorem small (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    (∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N →
      ∀ (X : SampleDomain → weightedSimplex 𝓔 N) (D : SampleDomain → (CoordIndex2 κ m → ZMod N₁)), Uniform2 (fun o => (X o, D o)) →
        dist ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X)
          ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y fun o => residualShiftAct (X o) (D o)) ≤
          PrimePowerApproximation.lowDigitSum sc 3) →
      TransferCertificate.familyNorm (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  obtain ⟨C₁, c₁, hO⟩ := ProjectedRefinementGram.trace_zero_on_real_span hH
  obtain ⟨C₃, c₃, hCBound⟩ := ProjectedFamilyNorm.exists_projected_family_norm_bound
  refine ⟨C₁ + C₃ + 1, c₁ + c₃ + 20, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hBoundPre hLogBound Q _ hQLower hQBound J hyp
  classical
  have hTenLe : (10 : ℝ) ≤ 10 ^ (5000 : ℕ) := le_self_pow₀ (by norm_num) (by norm_num)
  have hTwoLeT : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) (hTenLe.trans hE.prime_power_scale_of_bounds.1)
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLowFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos.le _
  by_cases hX : ∃ X : SampleDomain → weightedSimplex 𝓔 N, Uniform2 X
  swap
  · simp only [TransferCertificate.familyNorm, dif_neg hX]
    exact hLowFiveNonneg
  obtain ⟨X₀, hXProp⟩ := hX
  have hOneLeRatio : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) / ε := by
    have hOneLeNum : (1 : ℝ) ≤ ((C₁ + C₃ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 _
    rw [le_div_iff₀ hS.ε_pos]
    linarith [hS.epsBound]
  have hTPowPos : 0 < sc.T ^ 10 := pow_pos hTPos 10
  have hTwoTPowLeN : 2 * sc.T ^ 10 ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ (((C₁ + C₃ + 1 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ hOneLeRatio
    have h2 : sc.T ^ 11 ≤ sc.T ^ (c₁ + c₃ + 20) := pow_le_pow_right₀ hOneLeT (by omega)
    have h3 : 2 * sc.T ^ 10 ≤ sc.T ^ 11 := by
      rw [pow_succ]
      nlinarith
    have h4 := hS.alphaSizeBound
    have h5 := mul_le_mul_of_nonneg_right h1 (pow_pos hTPos (c₁ + c₃ + 20)).le
    linarith
  obtain ⟨N₁, hNDef⟩ : ∃ n : ℕ, n = ⌊(N : ℝ) / sc.T ^ 10⌋₊ := ⟨_, rfl⟩
  have hq : (2 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 := by
    rw [le_div_iff₀ hTPowPos]
    linarith
  have hOneLeN : 1 ≤ N₁ := by
    rw [hNDef]
    exact Nat.le_floor (by push_cast; linarith)
  haveI : NeZero N₁ := ⟨by omega⟩
  have hN1Le : (N₁ : ℝ) * sc.T ^ 10 ≤ N := by
    have h := Nat.floor_le (show (0 : ℝ) ≤ (N : ℝ) / sc.T ^ 10 by positivity)
    rw [← hNDef, le_div_iff₀ hTPowPos] at h
    exact h
  have hNLe9 : (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 := by
    have h1 := Nat.lt_floor_add_one ((N : ℝ) / sc.T ^ 10)
    rw [← hNDef] at h1
    have h2 : (1 : ℝ) ≤ N₁ := by exact_mod_cast hOneLeN
    have h3 : (N : ℝ) / sc.T ^ 10 ≤ 2 * N₁ := by linarith
    rw [div_le_iff₀ hTPowPos] at h3
    linarith
  obtain ⟨D, hDNondeg, hDIndep⟩ := exists_nondegenerate_indep (CoordIndex2 κ m → ZMod N₁) hXProp.1
  have hXD : Uniform2 (fun o => (X₀ o, D o)) := nondegenerate_pair_iff.2 ⟨hXProp, hDNondeg, hDIndep.symm⟩
  have hf : Function.Bijective (fun p : weightedSimplex 𝓔 N × (CoordIndex2 κ m → ZMod N₁) => (residualShiftAct p.1 p.2, p.2)) := by
    constructor
    · rintro ⟨x, d⟩ ⟨x', d'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, rfl⟩ := h
      exact Prod.ext ((SmallModulusShift.CarryCounting.weighted_simplex_shift_bijective3 𝓔 d).1 h1) rfl
    · rintro ⟨z, d⟩
      obtain ⟨x, hx⟩ := (SmallModulusShift.CarryCounting.weighted_simplex_shift_bijective3 𝓔 d).2 z
      exact ⟨(x, d), Prod.ext hx rfl⟩
  have hPairNondeg : Uniform2 (fun o => residualShiftAct (X₀ o) (D o)) :=
    Locality.nondegenerate_fst_of_pair (E := (fun o => residualShiftAct (X₀ o) (D o))) (E' := D) (Uniform2.comp hXD (is_balanced_map_of_bijective hf))
  have hDistY : dist ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ≤ PrimePowerApproximation.lowDigitSum sc 3 := hyp N₁ hN1Le X₀ D hXD
  have hu0 : ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀).mean2 = 0 := (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).mean X₀ hXProp
  have hCertX : Invariant2 X₀ ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) := (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).fix X₀ hXProp
  have hPairRel : pairing2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) ≤ PrimePowerApproximation.lowDigitSum sc 4 * norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) :=
    hO w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 hinj radius9 hBoundPre hLogBound
      Q (fun i => mul_T_pow_le_of_le sc (Nat.cast_nonneg _) (by omega) (hQLower i)) hQBound J N₁ hN1Le hNLe9 X₀ D hXD _ hu0 hCertX
  have hnx : norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    hCBound w sc g (hE.mono (by omega)) ε Θ r κ m N ϖ i₀ kl logTwoSteps (hS.mono (by omega) (by omega)) 𝓔 Q hQBound J _ hPairNondeg
  have hsq : norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ^ 2 ≤ pairing2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) := CutEstimates.normFromZero_sq_le_gram (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData) _ hPairNondeg
  have hNormEq : norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) = norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) := by
    rw [← TransferCertificate.unselectedFactor_eq_normFromZero (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) X₀ hXProp, ← TransferCertificate.unselectedFactor_eq_normFromZero (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) (fun o => residualShiftAct (X₀ o) (D o)) hPairNondeg]
  rw [TransferCertificate.unselectedFactor_eq_normFromZero (TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)) (fun o => residualShiftAct (X₀ o) (D o)) hPairNondeg]
  have hNormNonneg : 0 ≤ norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) := dist_nonneg
  have hx0 : 0 ≤ norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) := dist_nonneg
  have hPairRel2 : pairing2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ≤ norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) * norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) := (abs_le.1 (abs_inner_le_norm_mul_norm _ _)).2
  have hvx : norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ≤ norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) := by
    rcases eq_or_lt_of_le hNormNonneg with h | h
    · rw [← h]
      exact hx0
    · exact le_of_mul_le_mul_right (by nlinarith [hsq, hPairRel2]) h
  have hsub := (abs_le.1 (abs_inner_sub_le_norm_mul_dist ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀))).2
  have hdist : dist ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y X₀) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    rw [dist_comm]
    exact hDistY
  have hNormSqLe : norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ^ 2 ≤ PrimePowerApproximation.lowDigitSum sc 4 * norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) + norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) * PrimePowerApproximation.lowDigitSum sc 3 := by
    have h1 := mul_le_mul_of_nonneg_left hdist hx0
    rw [hNormEq] at hPairRel
    linarith
  have hLowThreeEq : PrimePowerApproximation.lowDigitSum sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have hLowFourEq : PrimePowerApproximation.lowDigitSum sc 4 = sc.T ^ (-(1 / 81 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have hLowFiveEq : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum
    norm_num
  have hLowThreeLeFour : PrimePowerApproximation.lowDigitSum sc 3 ≤ PrimePowerApproximation.lowDigitSum sc 4 := by
    rw [hLowThreeEq, hLowFourEq]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowThreeNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 3 := Real.rpow_nonneg hTPos.le _
  have hLowFourNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 4 := Real.rpow_nonneg hTPos.le _
  have hTRootNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos.le _
  have hb : norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ^ 2 ≤ 2 * PrimePowerApproximation.lowDigitSum sc 4 * sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : PrimePowerApproximation.lowDigitSum sc 4 * norm2 ((TransferCertificate.cutOutInWeight 1 (pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (fun o => residualShiftAct (X₀ o) (D o))) ≤ PrimePowerApproximation.lowDigitSum sc 4 * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left (hvx.trans hnx) hLowFourNonneg
    have h2 : norm2 ((pushForward (N := N) 𝓔 fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => residualShiftAct (X₀ o) (D o))) * PrimePowerApproximation.lowDigitSum sc 3 ≤ sc.T ^ (1 / 1000 : ℝ) * PrimePowerApproximation.lowDigitSum sc 4 :=
      mul_le_mul hnx hLowThreeLeFour hLowThreeNonneg hTRootNonneg
    linarith
  have hLowFiveSqBound : 2 * PrimePowerApproximation.lowDigitSum sc 4 * sc.T ^ (1 / 1000 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 5 ^ 2 := by
    rw [hLowFourEq, hLowFiveEq]
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := by
        calc (2 : ℝ) ^ (1000 : ℕ) ≤ 10 ^ (1000 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ 10 ^ (5000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
          _ ≤ sc.T := hE.prime_power_scale_of_bounds.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            norm_num
        _ ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h (by norm_num)
    have hA : sc.T ^ (-(1 / 81 : ℝ)) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) :=
      (Real.rpow_add hTPos _ _).symm
    have hB : (sc.T ^ (-(1 / 243 : ℝ))) ^ 2 =
        sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) * sc.T ^ (1 / 243 - 1 / 1000 : ℝ) := by
      rw [← Real.rpow_add hTPos, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    have hC : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 243 - 1 / 1000 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hpos : 0 ≤ sc.T ^ (-(1 / 81 : ℝ) + 1 / 1000) := Real.rpow_nonneg hTPos.le _
    rw [hB, mul_assoc, hA]
    linarith [mul_le_mul_of_nonneg_left (h2.trans hC) hpos]
  exact le_of_pow_le_pow_left₀ two_ne_zero hLowFiveNonneg (hb.trans hLowFiveSqBound)

end ZetaTheory.Filter.SmallShift
