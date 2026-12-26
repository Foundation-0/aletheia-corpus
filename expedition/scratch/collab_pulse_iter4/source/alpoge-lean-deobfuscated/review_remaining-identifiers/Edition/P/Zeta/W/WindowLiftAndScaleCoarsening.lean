/- Reading edition
Defines a scale window interval and a window family, coarsens a scale setup to fewer
variables and a larger power of T, and assembles existence of lifted moduli and window
approximations.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.D.DominatedWindowModuliPart2
public import P.ZeroEstimates.B.BandApproximantsYieldVanishingWeights
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

def scaleWindow (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : Set ℝ :=
  Set.Ioc (g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)) (g.β * Real.exp (((i₀ + logTwoSteps : ℕ) : ℝ) * g.η))

variable {w : ZeroEstimates.Setup2} in
def windowFamily {sc' : InfiniteDepthScaling} {κ m : ℕ} {Q' : Fin (m + 1) → ℕ} [∀ i, NeZero (Q' i)] {a : ℕ → ℝ → ℝ≥0}
    (ϖ : ℝ≥0) (R' : ℕ) (K : ∀ i, w.VanishingWeights sc' (Q' i) a) : StructuralData w (ResidueBox (κ := κ) Q') :=
  TransferCertificate.cutOutInWeight (5 * m) (combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v)

private theorem boxBound_mono2 {ω : PrimeWeights2} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.InDyadicRange Y ζ) (hζ : ζ ≤ ζ') : ω.InDyadicRange Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

private theorem wideScale_pow {c k j : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {T : ℝ} (hW : GridParameters c sc g T) (hOneLeT6 : 1 ≤ T) (hk : 1 ≤ k)
    (hkj : k * j ≤ c) : GridParameters j sc g (T ^ k) := by
  obtain ⟨hK, hKEta, hTPowLeBeta, hlo, hΛ, hWProp, hThin, hYAux⟩ := hW
  have hOneLeBeta2 : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT6).trans hTPowLeBeta
  have hOneLeBetaT : 1 ≤ g.β * T := one_le_mul_of_one_le_of_one_le hOneLeBeta2 hOneLeT6
  have hTLeTPow : T ≤ T ^ k := le_self_pow₀ hOneLeT6 (by omega)
  have hPowPowLe : (T ^ k) ^ j ≤ T ^ c := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hOneLeT6 hkj
  have hb : (g.β * T ^ k) ^ j ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ^ k ≤ (g.β * T) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta2 (by omega)) (by positivity)
    calc (g.β * T ^ k) ^ j ≤ ((g.β * T) ^ k) ^ j := pow_le_pow_left₀ (by positivity) h1 j
      _ = (g.β * T) ^ (k * j) := by rw [← pow_mul]
      _ ≤ (g.β * T) ^ c := pow_le_pow_right₀ hOneLeBetaT hkj
  refine ⟨hK.trans hTLeTPow, hKEta.trans hTLeTPow, hPowPowLe.trans hTPowLeBeta, hb.trans hlo, hb.trans hΛ, hWProp,
    boxBound_mono2 hThin (inv_anti₀ (by positivity) hPowPowLe), hYAux⟩

private theorem log_mul_le_of_le {n m : ℕ} {Y X : ℝ} (hm : m ≤ n) (hX : 0 ≤ X) (h : n * Real.log Y ≤ X) :
    m * Real.log Y ≤ X := by
  rcases le_or_gt 0 (Real.log Y) with hY | hY
  · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hY).trans h
  · have h0 : (m : ℝ) * Real.log Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
    linarith

private def restrictDepthAndRescale (sc : InfiniteDepthScaling) (m k : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k)
    (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4) (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling :=
  { sc with
    n := m
    one_le_n := h1
    depthBound2 := log_mul_le_of_le hm (by linarith [sc.hundred_le_T]) sc.depthBound2
    e := (sc.T ^ k)⁻¹
    tPowInvPos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) k)
    power_bound := by
      rw [one_div]
      exact inv_anti₀ (by linarith [sc.hundred_le_T]) (le_self_pow₀ (by linarith [sc.hundred_le_T]) (by omega))
    tauBound2 := hτ
    lambdaLe := hΛ }

private theorem environment_coarsen {c j k m : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (h : ScaleBounds7 c sc g) (hj : j ≤ c) (hjk : j ≤ k)
    (hPowTwentyLe2 : 20 ≤ k) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (hk : 1 ≤ k) (hτ : sc.τ ≤ ((sc.T ^ k)⁻¹ / sc.T) ^ 4)
    (hΛ : (sc.G / (sc.T ^ k)⁻¹) ^ 20 ≤ sc.ω.Λ) : ScaleBounds7 j (restrictDepthAndRescale sc m k h1 hm hk hτ hΛ) g := by
  have hOneLeT6 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨hScalarDom, hNormY, -⟩ := h.prime_power_scale_of_bounds
  obtain ⟨⟨⟨-, hInvBetaLeTau⟩, hW⟩, hPowLe, hPowAux, -⟩ := h
  have hOneLeBeta2 : 1 ≤ g.β := (one_le_pow₀ hOneLeT6).trans hW.2.2.1
  have hOneLeBetaT2 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta2 hOneLeT6
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := hOneLeT6.trans sc.threshold_le_half
  have he : (sc.T ^ k)⁻¹ ≤ (sc.T ^ j)⁻¹ := inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT6 hjk)
  have hMLogYLe : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := log_mul_le_of_le hm (Real.rpow_nonneg hTPos4.le _) hNormY
  have hInvPowLe : (sc.T ^ k)⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg hTPos4.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT6 hPowTwentyLe2)
  exact ⟨⟨⟨he, hInvBetaLeTau⟩, GridParameters.antitone_exponent2 hW hOneLeT6 hj⟩, (pow_le_pow_right₀ hOneLeBetaT2 hj).trans hPowLe,
    (pow_le_pow_right₀ hOneLeG5 hj).trans hPowAux, ⟨hScalarDom, hMLogYLe, hInvPowLe⟩⟩

private theorem scaleWindow_eq (g : ExtendedGridPoint) (i₀ kl logTwoSteps : ℕ) : WindowFamilyDefs.scaleWindow g i₀ kl logTwoSteps = scaleWindow g i₀ kl logTwoSteps := by
  have hf : Monotone fun i : ℕ => g.β * Real.exp ((i : ℝ) * g.η) := fun a b hab =>
    mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hab) g.etaPos.le)) g.betaPos.le
  have h := hf.biUnion_Ico_Ioc_map_succ (i₀ - kl) (i₀ + logTwoSteps)
  unfold WindowFamilyDefs.scaleWindow scaleWindow
  rw [← h]
  ext x
  simp only [Set.mem_iUnion, Finset.mem_Ico, Set.mem_Ico, ExtendedGridPoint.schemeTensor, Order.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, exists_prop]

theorem exists_window_lift (hH : BandApproximantExists) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    (∀ (α : CoordIndex2 κ m) (Q₀ : ℕ) [NeZero Q₀], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀ →
      Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.VanishingWeights sc Q₀ (windowIndicatorSum g i₀ kl logTwoSteps α))) →
    ∀ radius9 : ℝ, Real.log radius9 ≤ Θ ^ 2 →
    ∃ (R' : ℕ) (sc' : InfiniteDepthScaling) (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 ∧
      ScaleBounds7 c' sc' g ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.n = m ∧
      isModuliDominated ((g.β * sc.T) ^ c') Q' ∧ (∀ i, radius9 * (g.β * sc.T) ^ c' ≤ Q' i) ∧
      (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧ (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      Nonempty (∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q' α.2) (windowIndicatorSum g i₀ kl logTwoSteps α)) ∧
      Nonempty (∀ i, w.VanishingWeights sc' (Q' i)
        (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0)))) ∧
      ∃ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B := by
  obtain ⟨pairCurveIdeal, baseLevel, hLevelSpec⟩ := WindowFamilyDefs.exists_dominated_window_moduli hH c'
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 3000 * (baseLevel + c' + 21) * (baseLevel + 1) := ⟨_, rfl⟩
  have hD : 3000 * (baseLevel + c' + 21) ≤ c := by
    rw [hc]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)
  have hProdLeC : (baseLevel + c' + 20) * baseLevel ≤ c := by
    have hA : (baseLevel + c' + 21) * (baseLevel + 1) ≤ c := by
      rw [hc, mul_assoc]
      exact le_mul_of_one_le_left (Nat.zero_le _) (by norm_num)
    exact (Nat.mul_le_mul (by omega) (by omega)).trans hA
  clear hc
  have hProdTwentyLe : (baseLevel + c' + 20 + 1) * 20 ≤ c := by linarith
  refine ⟨pairCurveIdeal + 1, c, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS hEnvAssump radius9 hFinalAssump
  have hOneLeT6 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hW := hE.width_params_exist.2
  have hOneLeBeta2 : 1 ≤ g.β := (one_le_pow₀ hOneLeT6).trans hW.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta2 hOneLeT6
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := hOneLeT6.trans sc.threshold_le_half
  have hGPos : (0 : ℝ) < sc.G := by linarith
  have hm1 : 1 ≤ m := hS.one_le_m3
  have hmn : m ≤ sc.n := hS.mLeR.trans hS.r_le_n
  have hOneLeSum : 1 ≤ baseLevel + c' + 20 := by omega
  have hTPowLe : sc.T ^ (baseLevel + c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT6 (by omega)
  have hELeInv : sc.e ≤ (sc.T ^ (baseLevel + c' + 20))⁻¹ := hE.width_params_exist.1.1.trans (inv_anti₀ (pow_pos hTPos4 _) hTPowLe)
  have hτ' : sc.τ ≤ ((sc.T ^ (baseLevel + c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos4.le)
      (div_le_div_of_nonneg_right hELeInv hTPos4.le) 4)
  have hLambdaBound : (sc.G / (sc.T ^ (baseLevel + c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have h1 : sc.G * sc.T ^ (baseLevel + c' + 20) ≤ sc.G ^ (baseLevel + c' + 20 + 1) := by
      rw [show sc.G ^ (baseLevel + c' + 20 + 1) = sc.G * sc.G ^ (baseLevel + c' + 20) from pow_succ' _ _]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos4.le sc.threshold_le_half _) hGPos.le
    calc (sc.G / (sc.T ^ (baseLevel + c' + 20))⁻¹) ^ 20 = (sc.G * sc.T ^ (baseLevel + c' + 20)) ^ 20 := by rw [div_inv_eq_mul]
      _ ≤ (sc.G ^ (baseLevel + c' + 20 + 1)) ^ 20 := pow_le_pow_left₀ (by positivity) h1 20
      _ = sc.G ^ ((baseLevel + c' + 20 + 1) * 20) := (pow_mul _ _ _).symm
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hOneLeG5 hProdTwentyLe
      _ ≤ sc.ω.Λ := hE.lambdaLe
  have hEnvLevel : ScaleBounds7 baseLevel (restrictDepthAndRescale sc m (baseLevel + c' + 20) hm1 hmn hOneLeSum hτ' hLambdaBound) g :=
    environment_coarsen hE (by omega) (by omega) (by omega) hm1 hmn hOneLeSum hτ' hLambdaBound
  have hEnvC : ScaleBounds7 c' (restrictDepthAndRescale sc m (baseLevel + c' + 20) hm1 hmn hOneLeSum hτ' hLambdaBound) g :=
    environment_coarsen hE (by omega) (by omega) (by omega) hm1 hmn hOneLeSum hτ' hLambdaBound
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hε0 := hS.ε_pos
  have hOneLeRatio : (1 : ℝ) ≤ ((pairCurveIdeal + 1 : ℕ) : ℝ) / ε := by
    rw [le_div_iff₀ hε0]
    push_cast
    linarith [(Nat.cast_nonneg pairCurveIdeal : (0 : ℝ) ≤ pairCurveIdeal), hS.epsBound]
  have hS' : FilterParameterBounds pairCurveIdeal baseLevel (restrictDepthAndRescale sc m (baseLevel + c' + 20) hm1 hmn hOneLeSum hτ' hLambdaBound) g ε Θ m κ m N ϖ i₀ kl logTwoSteps := by
    refine ⟨hS.ε_pos, hS.epsBound, hS.etaLe, hS.hKeyEq, le_rfl, hm1, le_rfl, ?_, hS.kappaLe, hS.epsInvLe, hS.log_Y_le,
      hS.theta_ge_hundred, ?_, ?_, hS.kl_le_start, hS.indexLe, hS.varpiEq, hS.hKTwoEq, hS.kl_eq, ?_, hS.logNLe⟩
    · exact (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
    · have h := hS.cBound
      push_cast at h
      linarith
    · exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hS.baseLe2
    · refine le_trans ?_ hS.alphaSizeBound
      have hRatioNonneg : 0 ≤ (pairCurveIdeal : ℝ) / ε := div_nonneg (Nat.cast_nonneg _) hε0.le
      have hRatioLeSucc : (pairCurveIdeal : ℝ) / ε ≤ ((pairCurveIdeal + 1 : ℕ) : ℝ) / ε :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hε0.le
      have h1 : ((pairCurveIdeal : ℝ) / ε) ^ m ≤ (((pairCurveIdeal + 1 : ℕ) : ℝ) / ε) ^ r :=
        (pow_le_pow_left₀ hRatioNonneg hRatioLeSucc m).trans (pow_le_pow_right₀ hOneLeRatio hS.mLeR)
      exact mul_le_mul h1 (pow_le_pow_right₀ hOneLeT6 (by omega)) (by positivity) (by positivity)
  have hThetaCubeLe : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hThetaPos : (0 : ℝ) < Θ := by linarith
    have hl : (c : ℝ) * Real.log Θ ≤ Real.log sc.T := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hThetaPos _) hS.baseLe2
    have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
    have hc3 : (3000 : ℝ) ≤ c := by exact_mod_cast (show 3000 ≤ c by linarith)
    have hMulLe := mul_le_mul_of_nonneg_right hc3 hLogThetaNonneg
    rw [Real.rpow_def_of_pos hTPos4, ← Real.exp_log (pow_pos hThetaPos 3), Real.log_pow]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hMLogY : (m : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 := by
    have h4 : 4 * Θ ^ 2 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ, hS.theta_ge_hundred]
    rcases le_or_gt 0 (Real.log sc.Y) with hY | hY
    · have hmLeTheta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
      have h2 : (m : ℝ) * Real.log sc.Y ≤ Θ ^ 2 := by
        rw [sq]
        exact mul_le_mul hmLeTheta hS.log_Y_le hY (by linarith)
      linarith
    · have h0 : (m : ℝ) * Real.log sc.Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hY.le
      have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTPos4.le _
      linarith
  have hLevelProp : GridParameters baseLevel sc g (sc.T ^ (baseLevel + c' + 20)) := wideScale_pow hW hOneLeT6 hOneLeSum hProdLeC
  have hb : (g.β * sc.T ^ (baseLevel + c' + 20)) ^ baseLevel ≤ (g.β * sc.T) ^ c := by
    have h1 : g.β * sc.T ^ (baseLevel + c' + 20) ≤ (g.β * sc.T) ^ (baseLevel + c' + 20) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta2 (by omega)) (by positivity)
    calc (g.β * sc.T ^ (baseLevel + c' + 20)) ^ baseLevel ≤ ((g.β * sc.T) ^ (baseLevel + c' + 20)) ^ baseLevel :=
          pow_le_pow_left₀ (by positivity) h1 baseLevel
      _ = (g.β * sc.T) ^ ((baseLevel + c' + 20) * baseLevel) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT hProdLeC
  have hTauLe : sc.τ ≤ ((sc.T ^ (baseLevel + c' + 20)) ^ baseLevel)⁻¹ := by
    have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [one_div]; exact inv_le_one_of_one_le₀ hOneLeT6)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT6
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.tPowInvPos.le hTPos4.le) (h1.trans he1) (by norm_num)
    have h3 : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ (baseLevel + c' + 20)) ^ baseLevel)⁻¹ := by
      rw [← pow_mul]
      exact inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT6 hProdLeC)
    exact sc.tauBound2.trans (h2.trans (h1.trans (hE.width_params_exist.1.1.trans h3)))
  obtain ⟨Q', hQNonneg, hQR, hLogQ, hQLe, hQBound, ⟨gate⟩, R', hR1, hSqBound⟩ :=
    hLevelSpec w (restrictDepthAndRescale sc m (baseLevel + c' + 20) hm1 hmn hOneLeSum hτ' hLambdaBound) g hEnvLevel ε Θ m κ m N ϖ i₀ kl logTwoSteps hS' hMLogY
      (by show GridParameters baseLevel sc g ((sc.T ^ (baseLevel + c' + 20))⁻¹)⁻¹; rw [inv_inv]; exact hLevelProp)
      (by show (g.β * ((sc.T ^ (baseLevel + c' + 20))⁻¹)⁻¹) ^ baseLevel ≤ sc.G; rw [inv_inv]; exact hb.trans hE.hundred_le_lam)
      (by show sc.τ ≤ ((((sc.T ^ (baseLevel + c' + 20))⁻¹)⁻¹) ^ baseLevel)⁻¹; rw [inv_inv]; exact hTauLe)
      radius9 hFinalAssump
  have hLogQLe : ∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (hQLe i).trans (half_le_self (Real.rpow_nonneg hTPos4.le _))
  obtain ⟨B, -, -, hB, -⟩ := exists_disjoint_uniform_copy (ResidueBox (κ := κ) Q') ∅
  refine ⟨R', restrictDepthAndRescale sc m (baseLevel + c' + 20) hm1 hmn hOneLeSum hτ' hLambdaBound, Q', hQNonneg, hR1, hSqBound, hEnvC, rfl, rfl, rfl, rfl, hQBound, ?_,
    hLogQ, hQLe, ?_, ?_, B, hB⟩
  · intro i
    have hPowNonneg : (0 : ℝ) ≤ (g.β * sc.T) ^ c' := pow_nonneg (by positivity) c'
    calc radius9 * (g.β * sc.T) ^ c' ≤ max 1 radius9 * (g.β * sc.T) ^ c' :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hPowNonneg
      _ ≤ Q' i := hQR i
  · exact ⟨fun α => (hEnvAssump α (Q' α.2) (hLogQ _) (hLogQLe _)).some⟩
  · rw [← scaleWindow_eq g i₀ kl logTwoSteps]
    exact ⟨gate⟩

end ZetaTheory.Filter
