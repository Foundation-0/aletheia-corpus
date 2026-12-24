/- Reading edition
For each target exponent, finds an exponent under which stage hypotheses yield moduli with
controlled logarithms and admissible approximant data for every coordinate.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.G.GridProfileBandSteps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.GridProfileSteps

set_option maxHeartbeats 800000 in
theorem exists_moduli_for_stage : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
    [Nonempty σ] {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : ExtendedGridPoint) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ ScaleConditions2 c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      IsAdmissibleZeta.LevelInductionData c' sc g e (boundedStepFamily h η (scaledIndicatorWeights A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.VanishingWeights sc (Q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl Rest _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH hScaleBound hSup hAuxBound2 hlo
    hU hUT hOneLeH7
  classical
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hOneLeTPowSucc : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ hOneLeT
  have hOneLeH2 : 1 ≤ h := hOneLeTPowSucc.trans hScaleBound.threshold_le_half
  have hHPos : 0 < h := by linarith
  have hOneLeHT : 1 ≤ h * sc.T := by nlinarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hΘ : Real.log sc.T ≤ Θ := hScaleBound.log_square_le_of_size
  have hThetaNonneg : 0 ≤ Θ := hLogTNonneg.trans hΘ
  have hHTPowSuccLeLo : (h * sc.T) ^ (c' + 1) ≤ sc.lo := hScaleBound.lamLower
  have hOneLeY : 1 ≤ sc.Y := ((one_le_pow₀ hOneLeHT).trans hHTPowSuccLeLo).trans (lo_le_Y sc)
  have hYPos : 0 < sc.Y := by linarith
  have hCMulLogHTLeTheta : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (hHTPowSuccLeLo.trans (lo_le_Y sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
    push_cast at h1
    nlinarith [hScaleBound.nLe]
  have hHTPowLeExpTheta : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hCMulLogHTLeTheta
  have hYPowLeExpTheta : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hScaleBound.secondUpperBound
  have hTHundredthLeExpTheta : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos hTPos]
    exact Real.exp_le_exp.2 (by nlinarith)
  have hTLeExpTheta : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log hTPos).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have hEightLeExpTheta : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have hTRpowGeOne : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hLogQNonneg : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (hOneLeQ α)
  have hCSuccMulLogTNonneg : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) hLogTNonneg
  have hLogHnLeU : Real.log Hn ≤ U := by
    have := hU α₀
    have := hLogQNonneg α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have hTThousandthLeTDivHundred : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) hScaleBound.prime_power_scale_of_bounds.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, hHDef⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have hFloorTHundredthNonneg : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hOneLeH : 1 ≤ H := by rw [hHDef]; linarith
  have hHUpper : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [hHDef]; nlinarith
  have hLogHLeTHundredth : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) hHUpper
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow hTPos]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, hEDef⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ hOneLeHT
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le hOneLeH hp1
  have hHMulHTPowLeE : H * (h * sc.T) ^ c' ≤ E := by rw [hEDef]; exact Nat.le_ceil _
  have hELeTwiceProduct : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [hEDef]
    linarith
  have hEExpBound : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (hHUpper.trans ?_) hHTPowLeExpTheta (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hTHundredthLeExpTheta (by linarith)
    linarith
  obtain ⟨M, hMDef⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hOneLeExpMaxLo : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have hOneLeYPow : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hOneLeY
  have hOneLeMProduct : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hOneLeExpMaxLo hOneLeYPow) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [hMDef]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [hMDef]
    linarith
  have hMExpBound : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) hYPowLeExpTheta (by positivity)
        (by positivity)) hHTPowLeExpTheta (by positivity) (by positivity)
    linarith
  have hOneLeEReal : (1 : ℝ) ≤ E := hB1.trans hHMulHTPowLeE
  have hOneLeE3 : 1 ≤ E := by exact_mod_cast hOneLeEReal
  have hOneLeMReal : (1 : ℝ) ≤ M := hOneLeMProduct.trans hM1
  have hOneLeM4 : 1 ≤ M := by exact_mod_cast hOneLeMReal
  obtain ⟨F, hFDef⟩ : ∃ F : σ → ℕ, F = fun α => if e.IsUpperIndex α then E else 1 := ⟨_, rfl⟩
  have hOneLeF : ∀ α, 1 ≤ F α := fun α => by rw [hFDef]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [hFDef]; dsimp only; split_ifs <;> omega
  have hFUp : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.IsUpperIndex (e.up π) := ⟨π, rfl⟩
    rw [hFDef]; simp [hu]
  have hFLo : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.IsUpperIndex (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [PairDecomposition.up, PairDecomposition.lo] at h'
    rw [hFDef]; simp [hn]
  have hOneLeFCast : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast hOneLeF α
  have hFCastLeE : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, hQDef⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have hQCastEq : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [hQDef]; push_cast; ring
  have hQNeZero : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [hQDef]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := hOneLeF α; omega)⟩
  have hMLeQ : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [hQCastEq]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hOneLeQ α) (Nat.cast_nonneg M)) (hOneLeFCast α) zero_le_one
          (by positivity)
  have hQRealPos : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [hMLeQ α]
  have hLogQUpper2 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [hQCastEq]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul hMExpBound ((hFCastLeE α).trans hEExpBound) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right hEightLeExpTheta h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [hOneLeQ α])
        _ = _ := by ring
    have hqRealPos : (0 : ℝ) < q α := by linarith [hOneLeQ α]
    have hHnPos : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (hQRealPos α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos hqRealPos hHnPos).ne' (Real.exp_pos _).ne', Real.log_mul hqRealPos.ne' hHnPos.ne',
          Real.log_exp]
  have hLogQLeU : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [hLogQUpper2 α, hU α]
  have hMaxLoLeLogQ : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hOneLeYPow hp1)
        linarith [hMLeQ α]
  have hFiftyLeTheta : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) hScaleBound.prime_power_scale_of_bounds.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have hEtaPos : 0 < η := hScaleBound.etaPos
  have hEtaLeOneDivFifty : η ≤ 1 / 50 := by
    have h1 := hScaleBound.etaLe
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg hThetaNonneg, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) hFiftyLeTheta
  have hExpKOneEtaBound : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have hKOneEtaLeOne : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have hInvTLeEta : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ ≤ η := hScaleBound.rpowEq
  have hKOneLeT : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hInvTLeEta (Nat.cast_nonneg _)).trans hKOneEtaLeOne
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 hTPos.le
      _ = sc.T := one_mul _
  have hTPowLeTPowSucc : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ hOneLeT (Nat.le_succ c')
  have hMulTPowMono : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ hOneLeHT (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) hTPowLeTPowSucc
  subst hHDef
  refine ⟨⟨h, η, k₁.toNat, hHPos, hEtaPos, hEtaLeOneDivFifty⟩, Q, hQNeZero, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨hScaleBound.power_bound.trans hinv, hScaleBound.hLowScale⟩, hKOneLeT, hExpKOneEtaBound.trans (by linarith), ?_, ?_, ?_, hScaleBound.lowerBound4, ?_,
      hScaleBound.tauLe⟩
    · exact (pow_le_pow_right₀ hOneLeT (Nat.le_succ c')).trans hScaleBound.threshold_le_half
    · exact hMulTPowMono.trans hScaleBound.lamLower
    · exact hMulTPowMono.trans hScaleBound.lambdaLe
    · intro P hP
      obtain ⟨p1, p2⟩ := hScaleBound.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact hMulTPowMono.trans hScaleBound.scaleCondition
  ·
    have hTPowLeM : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeH2) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le hOneLeExpMaxLo hOneLeYPow)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.mLeN, fun α => (step_decreasing_and_le_one (hH.ok α)).1,
      fun α => (step_decreasing_and_le_one (hH.ok α)).2, fun α => step_isBandConstant (hH.ok α) hH.kZeroNonneg _ rfl rfl rfl,
      fun α j μ hMu => exists_band_of_step_ne_zero (hH.ok α) hH.kZeroNonneg _ rfl rfl hMu,
      scaled_indicator_interlaced e hH.hHalfLeA hH.a_le_one hH.pairStepBounds, ?_, ?_, ?_, ?_, ?_, hOneLeH, hLogHLeTHundredth, hScaleBound.hMLePow.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hHundredLeT
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := hAuxBound2 α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [hOneLeQ α])
    · intro α
      rw [hQCastEq]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left hTPowLeM (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (hOneLeFCast α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) hOneLeExpMaxLo
      dsimp only
      linarith [hMLeQ α]
    · intro α
      linarith [hLogQLeU α]
    · intro π
      dsimp only
      rw [hQCastEq, hQCastEq, hFUp, hFLo]
      have hQLoLeQUp : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.pairRatioLowerBound π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le hOneLeH7 (by linarith [hH.lowerBound7])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [hOneLeQ (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul hHMulHTPowLeE (mul_le_mul_of_nonneg_right hQLoLeQUp (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (hMaxLoLeLogQ α), hLogQLeU α, fun z hz => by linarith [hLogQUpper2 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (hMaxLoLeLogQ α)) (by linarith [hLogQLeU α])

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
