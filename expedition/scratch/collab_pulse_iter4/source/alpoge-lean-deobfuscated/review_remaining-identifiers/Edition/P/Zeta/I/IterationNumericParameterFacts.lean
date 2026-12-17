/- Reading edition
Collects the numeric inequalities about Θ, T, h, η and the stage lengths into one
structure, and derives them from the iteration hypotheses when the constant c is large
enough.
-/

module
public import P.Zeta.I.IterationHypothesisBundles
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound.IterationAssembly
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction ZetaTheory.MatrixExpBound

def scaledParameterBound (supportedSet degree10 cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (supportedSet + degree10 + cS + ⌈c₁⌉₊ + 1)

structure IterationNumericFacts (supportedSet c : ℕ) (Θ : ℝ) (sc : InfiniteDepthScaling) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  hThetaLarge4 : 10 ^ 9 ≤ Θ
  hundred_le_T : 10 ^ 5000 ≤ sc.T
  hThetaPowLeT7 : ∀ n ≤ c, Θ ^ n ≤ sc.T
  logT2 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  etaPos : 0 < η
  etaLe : η ≤ Θ ^ (-(c : ℝ))
  hoLeOne2 : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  hCardLower : 2 ≤ M
  hMLePow : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  hMSqLeTheta : (m : ℝ) ^ 2 ≤ Θ
  hNLeTwoTheta : N ≤ 2 * Θ
  length_nonneg2 : 0 ≤ len
  hLenLeN : len ≤ N
  heZero : 1 ≤ e 0
  stage_bounds : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  hErrorScaleBound : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  kLowerBound : (Θ ^ 4) ^ supportedSet * Θ ^ 20 ≤ (thetaPowerCeil supportedSet Θ : ℝ)
  hKLe11 : (thetaPowerCeil supportedSet Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20)
  lowerBound7 : Θ ^ ((c : ℝ) / 2) ≤ hAdjacentPair sc G (thetaPowerCeil supportedSet Θ)
  min_le : hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) ≤ sc.T
  hVarpiNonneg : 0 ≤ sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ))
  hVarpi : sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (jointJetMatrix supportedSet h Θ : ℝ) = scaledHeight3 h Θ / thetaPowerCeil supportedSet Θ
  hAuxCondition4 : h / Θ ^ (4 * supportedSet + 10) ≤ (jointJetMatrix supportedSet h Θ : ℝ)
  heightBound7 : (jointJetMatrix supportedSet h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supportedSet + 10)

theorem numericFacts_of_hypotheses (supportedSet c : ℕ) (hc : 10 ^ 6 * (supportedSet + 1) ≤ c) {Θ : ℝ} {w : Setup2} {sc : InfiniteDepthScaling} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : IterationHypotheses (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    IterationNumericFacts supportedSet c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.hThetaLarge4
  have hThetaGeOne : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have hThetaPos : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos hThetaGeOne
  have hThetaGe20 : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have hTHuge : (10 : ℝ) ^ 5000 ≤ sc.T := env.prime_power_scale_of_bounds.1
  have hTGeOne : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTHuge
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hTGeOne
  have hLogNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hTGeOne
  have hThetaPowLe : Θ ^ c ≤ sc.T := env.powerBound2
  have hTPowLeH : sc.T ^ c ≤ h := env.threshold_le_half
  have hHNonneg : 0 ≤ h := le_trans (pow_nonneg hTPos.le _) hTPowLeH
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact hThetaPowLe
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hDegLe : ((4 * supportedSet + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (supportedSet + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ supportedSet := Nat.cast_nonneg supportedSet
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hLogPos : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have hCLogNonneg : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 hLogNonneg
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.one_le_initial]; exact_mod_cast he0
  have hMSqGe : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have hMSqLe : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.hErrorScaleBound 0 (Nat.zero_le _))
  have hEBound : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hMSqGe) (H.hErrorScaleBound s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.stepGap k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.hErrorScaleBound s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) hThetaPos.le]
  have hCardGe : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hCLogLe : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.lamLower
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.one_le_log_Y)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ PrimePowerApproximation.lowDigitSum; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul hThetaPos.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ supportedSet * Θ ^ 20 = Θ ^ (4 * supportedSet + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supportedSet * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ hThetaGeOne
  have hPowLeDeg : (Θ ^ 4) ^ supportedSet * Θ ^ 20 ≤ (thetaPowerCeil supportedSet Θ : ℝ) := by unfold thetaPowerCeil; exact Nat.le_ceil _
  have hkle : (thetaPowerCeil supportedSet Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ supportedSet * Θ ^ 20) := by
    unfold thetaPowerCeil; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hDegPos : (0 : ℝ) < thetaPowerCeil supportedSet Θ := lt_of_lt_of_le one_pos (hx1.trans hPowLeDeg)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add hThetaPos]; congr 1; ring
  have hTwoDegLe : 2 * (thetaPowerCeil supportedSet Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (thetaPowerCeil supportedSet Θ : ℝ) ≤ 4 * Θ ^ (4 * supportedSet + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * supportedSet + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * supportedSet + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * supportedSet + 21 = (4 * supportedSet      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          hThetaGeOne hDegLe
  have hThetaLeJ : Θ ^ ((c : ℝ) / 2) ≤ hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) := by
    unfold hAdjacentPair
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (thetaPowerCeil supportedSet Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hTwoDegLe (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.scaleCondition
    · exact (Real.rpow_le_rpow_of_exponent_le hThetaGeOne (by linarith)).trans hPc
  have hJPos : 0 < hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) := lt_of_lt_of_le (by positivity) hThetaLeJ
  have hϖ : sqrtLogRatio (hAdjacentPair sc G (thetaPowerCeil supportedSet Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize hAdjacentPair sc G (thetaPowerCeil supportedSet Θ) = J at hThetaLeJ hJPos ⊢
    unfold sqrtLogRatio
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt hJPos.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have hLogLeSqrt : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div hJPos.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt hThetaLeJ
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hThetaPos.le] at h1
      have hCQuarter : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [hCQuarter]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add hThetaPos, ← Real.rpow_add hThetaPos]; congr 1; ring
    have hThetaPowGe : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := hDegLe; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := hThetaGe20
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le hThetaGeOne h1
    have hLogLeJ : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right hThetaPowGe hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ hJPos]
    exact hLogLeJ
  have hAuxNonneg : 0 ≤ scaledHeight3 h Θ := by unfold scaledHeight3; positivity
  have ht : (jointJetMatrix supportedSet h Θ : ℝ) = scaledHeight3 h Θ / thetaPowerCeil supportedSet Θ := by
    show (((scaledHeight3 h Θ / thetaPowerCeil supportedSet Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg hAuxNonneg (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * supportedSet + 10) := by positivity
  have hsplit : Θ ^ (4 * supportedSet + 20) = Θ ^ (4 * supportedSet + 10) * Θ ^ 10 := by ring
  have hJetLower : h / Θ ^ (4 * supportedSet + 10) ≤ (jointJetMatrix supportedSet h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP hDegPos]
    unfold scaledHeight3
    calc h * (thetaPowerCeil supportedSet Θ : ℝ) ≤ h * (2 * Θ ^ (4 * supportedSet + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle hHNonneg
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * supportedSet + 10) := by rw [hsplit]; ring
  have hJetUpper : (jointJetMatrix supportedSet h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supportedSet + 10) := by
    rw [ht, div_le_div_iff₀ hDegPos hP]
    unfold scaledHeight3
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * supportedSet + 10) = 2 * h * Θ ^ (4 * supportedSet + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (thetaPowerCeil supportedSet Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hPowLeDeg (by positivity)
  exact
    { hThetaLarge4 := hΘ
      hundred_le_T := hTHuge
      hThetaPowLeT7 := fun n hn => (pow_le_pow_right₀ hThetaGeOne hn).trans hThetaPowLe
      logT2 := hCLogLe
      T_pow := fun n hn => (pow_le_pow_right₀ hTGeOne hn).trans hTPowLeH
      etaPos := env.etaPos
      etaLe := env.etaLe
      hoLeOne2 := ho₁
      hCardLower := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 hCardGe) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      hMLePow := by
        rw [hcard]
        have h1 := H.hMLePow
        push_cast at h1
        linarith
      hMSqLeTheta := hMSqLe
      hNLeTwoTheta := hS.trans hX
      length_nonneg2 := Nat.cast_nonneg _
      hLenLeN := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      heZero := he0
      stage_bounds := fun s hs => ⟨hmono s hs, H.power_bound s hs⟩
      hErrorScaleBound := hEBound
      kLowerBound := hPowLeDeg
      hKLe11 := hkle
      lowerBound7 := hThetaLeJ
      min_le := by unfold hAdjacentPair; exact min_le_right _ _
      hVarpiNonneg := by unfold sqrtLogRatio; exact Real.sqrt_nonneg _
      hVarpi := hϖ
      t_eq := ht
      hAuxCondition4 := hJetLower
      heightBound7 := hJetUpper }

end ZetaTheory.MatrixExpBound.IterationAssembly
