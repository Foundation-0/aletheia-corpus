/- Reading edition
Combines band approximation, inductive depth, height, perturbation and truncation
hypotheses to bound a Frobenius weighted prime sum of quartic kernel differences by a log
term plus a decaying error.
-/

module
public import P.AuxiliaryBounds.H.HarmonicBalanceLogBound
public import P.AuxiliaryBounds.T.TowerParametersForSplitPrimes
public import P.AuxiliaryBounds.G.GridBandApproximantsFromIntervals
public import P.ZeroEstimates.A.AggregatedPrimeSumFinalBound
public import P.AuxiliaryBounds.F.FrobeniusWeightedPrimeSumEstimates
public import P.AuxiliaryBounds.T.TowerAssemblyScaleBounds
public import P.AuxiliaryBounds.P.PrimeSumKernelIntegralBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field ZeroEstimates.DepthProfileBounds2 ZeroEstimates.Field.Quantitative2.FrobeniusPrimeSumBounds

set_option maxHeartbeats 800000 in
theorem weighted_prime_sum_diff_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L)
    (hAux26 : InductiveDepthStep L) (hC : CombinedHeightEstimate L) (hR : PerturbationDistanceBound L) (hAuxBound13 : TruncatedRectangleEstimate L) :
    ∃ c c' growthExponent3 cH : ℕ, 1 ≤ c ∧ ∃ C : ℝ, ∀ (w : Setup2 L) (m : ℕ) (q₀ : Nat.Primes)
      (P : TowerAssemblyParams w c c' growthExponent3 cH m q₀) (σ : L ≃ₐ[ℚ] L),
      ∑ p ∈ Finset.Iic ⌊((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2⌋₊ with p.Prime, frobeniusShare L σ p * Real.log p *
          (quarticKernelIntegral ((m : ℝ) ^ 2 / p) / (m : ℝ) ^ 2 -
            quarticKernelIntegral (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2 / p) /
              (Real.exp (P.Lp * P.g.η) * (m : ℝ) ^ 2)) ≤
        4 / (Fintype.card w.D : ℝ) * Real.log q₀ + C * P.ℓ ^ (2 * c + 8) / m := by
  obtain ⟨c, c', hc, hcPrime⟩ := hAux26
  obtain ⟨growthExponent3, hineq⟩ := exists_main_band_estimate L hH hC hR hAuxBound13
  obtain ⟨cH, hcH⟩ := exists_vanishing_weights_wide L hH
  refine ⟨c, c', growthExponent3, cH, hc, 10 ^ 7 * ((c : ℝ) + growthExponent3 + 1) ^ 2, fun w m q₀ P σ => ?_⟩
  obtain ⟨k, r, params, iA, hTauFixTwo, F, kappa, hkReal, hkle, hKappaLo, hKappaLeHiMulEll, hBounded, hHLocal, h1, h0, hiAux, hFAux, hF, hFa, hFAdditional,
    hFLeT2, hsum, hn, hControl10⟩ := hcPrime w m P.ℓ P.sc P.sc₁ P.g P.Lp P.hCPrimeLeM P.hTwoLeEll P.n_eq P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁
    P.G₁ P.lo₁ P.Y₁ P.bound_spec P.hScaleValid P.scale_le_S P.hLogYLeEll P.hEllLeM3 P.hEllPowLeM2 P.etaLe2 P.hParameterBound7 P.hBetaEtaBound
    P.hTPowBound5
  clear hcPrime
  have hTwoLeM : (2 : ℝ) ≤ m := P.hTwoLeEll.trans P.hEllLeM3
  have hm0 : (0 : ℝ) < m := by linarith only [hTwoLeM]
  have hβ := P.g.beta_pos
  have hη := P.g.eta_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hOneLeMPow : (1 : ℝ) ≤ (m : ℝ) ^ c := one_le_pow₀ (by linarith)
  have hOneLeQ : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hCardDPos : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast hCardDPos
  obtain ⟨hOneLeZ, hFourZLeT, hZT, hLogBound, hDivMul, -, -, hExpBound, hKT, -, hmLeT, hUpperAll, hOneLeModulus, hCardLogModulusLeT, hModulusAux, -, hLevelParam, hLevelAux,
    hKEtaLeTwoEll, hzLeMEllPow, hlq, hConstantNonneg2, hY⟩ := tower_assembly_scale_bounds P hc
  set ℓ := P.ℓ with hℓ
  set β := P.g.β with hBetaDef
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with hVrPos
  have hTwoLeVr : 2 ≤ vr := P.hTwoLeExpLEta
  set j₀ := β * vr with hGridLowerBound
  set wd := j₀ * (m : ℝ) ^ c with hVariance
  set M := (m : ℝ) * wd with hM
  set a := (m : ℝ) ^ 2 * wd with ha
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with hDataZ
  have hWdPos : 0 < wd := by positivity
  have ha0 : 0 < a := by positivity
  have hmM : (m : ℝ) * M = a := by rw [hM, ha]; ring
  have hHundredLeT : 100 ≤ T := P.sc.hundred_le_T
  have hFourZPowCardLeT : (4 * Z) ^ Fintype.card w.D ≤ T := P.hPowCardLe
  have hFourALeBetaExp : 4 * a ≤ β * Real.exp (P.g.K * P.g.η) := P.hBetaEtaBound
  have hThirtyTwoCMLeZ : 32 * (c : ℝ) * m ≤ Z := P.hCLarge3
  have : NeZero P.commonModulus := ⟨by omega⟩
  have hLogModulusNonneg : 0 ≤ Real.log (P.commonModulus : ℝ) := Real.log_nonneg (by exact_mod_cast hOneLeModulus)
  obtain ⟨modulusPred, hgq⟩ : ∃ modulusPred : ℕ → ℕ, ∀ n, modulusPred n + 1 = P.targetModulus n :=
    ⟨fun n => P.targetModulus n - 1, fun n => Nat.sub_add_cancel (P.hPos28 n)⟩
  have hModulusPredCast : ∀ n, (↑(modulusPred n) + 1 : ℝ) = (P.targetModulus n : ℝ) := fun n => by rw [← hgq]; push_cast; ring
  obtain ⟨hParamLower, hParamUpper, hParamAux⟩ := tower_modulus_factor_and_log_bounds P hc
  have hCardLogSuccLeT : ∀ n ≤ 2 * m, (Fintype.card w.D : ℝ) * Real.log ((modulusPred n + 1 : ℕ) : ℝ) ≤ T := by
    intro n hn
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) (by positivity)) hCardLogModulusLeT
    rw [hgq]; exact_mod_cast hUpperAll n hn
  have hScaleSpec : w.HasWitnessAtScale cH P.sc₁ P.g P.T' := by
    have h := P.hValidScale7; unfold Setup2.HasWitnessAtScale GridSizeBounds at h ⊢; rw [P.lo₁, P.ω₁, P.Y₁]; exact h
  have hFamilyNonempty : ∀ α, Nonempty (w.VanishingWeights P.sc₁ 1 (modulusPred (params α).n + 1) (P.g.bandIndicatorProfile (iA α) (hTauFixTwo α))) := by
    intro α
    have hb := hBounded α
    rw [← P.g.intervalRect_toBoundedStep hb.2.2.2.2.2]
    refine hcH w 1 P.sc₁ P.g P.T' (by rw [P.T₁]; exact P.hTBound6) (by rw [P.e₁]; exact P.hInvTPrimeLeE) hScaleSpec
      (by rw [P.G₁]; exact P.hBetaTPrimePowLeG) (by rw [P.τ₁]; exact P.hTauUpper3) (by rw [P.τ₁]; exact P.hInvBetaLeTau2) _ _
      (RectangleRepresentation.toBoundedStep_isBounded _ (fun i => ?_)) (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) ?_ ?_
    · rw [P.n₁]; unfold ExtendedGridPoint.intervalRect; dsimp only; split_ifs <;> omega
    · rw [P.n₁, pow_one, P.Y₁, hgq]; exact P.hModulusLower _ hb.2.2.1
    · rw [P.T₁]; exact hCardLogSuccLeT _ hb.2.2.1
  have hJB : ∀ α, Nonempty (w.VanishingWeights P.sc σ P.commonModulus ((params α).truncatedDifferenceProfile (iA α))) := by
    intro α
    have hb := hBounded α
    rw [← (params α).towerRect_toBoundedStep (iA := iA α) (hb.2.2.2.2.1.trans hb.2.2.2.2.2)]
    refine hcH w σ P.sc P.g P.T' P.hTBound6 P.hInvTPrimeLeE P.hValidScale7 P.hBetaTPrimePowLeG P.hTauUpper3 P.hInvBetaLeTau2 _ _
      (RectangleRepresentation.toBoundedStep_isBounded _ (fun i => ?_)) (RectangleRepresentation.toBoundedStep_adapted _) (RectangleRepresentation.toBoundedStep_le_one _) ?_ hCardLogModulusLeT
    · rw [P.n_eq]; unfold TowerConstants2.towerRect TowerConstants2.tensorPowBinomTerm; dsimp only
      have := (params α).anti (Nat.zero_le i); have := hb.2.2.1; unfold TowerConstants2.n at *; split_ifs <;> omega
    · rw [P.n_eq]; exact P.hProductLeModulus2
  have stepA := fun α => (hFamilyNonempty α).some
  have JB := fun α => (hJB α).some
  obtain ⟨levelFamily, hLevelFamily⟩ := hControl10 1 σ P.commonModulus modulusPred P.hProductLeModulus P.hLogModulusLeMEllSq
    (fun α => by
      have hb := hBounded α
      obtain ⟨hA1, hA2⟩ := P.hFamilyLowerBounds (params α).n hb.2.2.1
      refine ⟨by rw [hModulusPredCast]; exact hA1, ?_, by rw [hModulusPredCast]; exact hA2⟩
      rw [hgq]; exact hUpperAll _ hb.2.2.1) stepA JB
  have htA : ∀ α, hTauFixTwo α < P.g.K := by
    intro α
    by_contra hcon
    rw [not_lt] at hcon
    have he : Real.exp (P.g.K * P.g.η) ≤ Real.exp (hTauFixTwo α * P.g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast hcon) hη.le)
    have h2 : r α * a ≤ 2 * a := mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le
    have h3 := mul_le_mul_of_nonneg_left he hβ.le
    have h4 := hHLocal α
    linarith only [h2, h3, h4, hFourALeBetaExp, ha0]
  have hFourJLeA : 4 * j₀ ≤ a := by
    have hFourLeMSq : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hTwoLeM]
    have hmm : (4 : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ c := by nlinarith only [hFourLeMSq, hOneLeMPow]
    have hj : 0 < j₀ := by positivity
    calc 4 * j₀ ≤ ((m : ℝ) ^ 2 * (m : ℝ) ^ c) * j₀ := mul_le_mul_of_nonneg_right hmm hj.le
      _ = a := by rw [ha, hVariance]; ring
  have hD : ∀ α, DepthProfileBounds (r α) ((params α).n) (F α) (params α).depthProfile m c M j₀ vr a (vr * j₀) := fun α =>
    { hHalfLeR := (hBounded α).1
      r_le := (hBounded α).2.1
      hFNonneg := fun μ h => (hF α μ h).1
      hFLeM2 := fun μ h => (hF α μ h).2.trans (min_le_left _ _)
      hMulFLe := fun μ h => by
        have hμ : 0 < μ := lt_of_lt_of_le (by positivity) h
        have := (hF α μ h).2.trans (min_le_right _ _)
        rw [le_div_iff₀ hμ] at this; linarith only [this]
      hFAlmostAntitone := hFa α
      hMulFMonotone := fun μ hμ μ' hμ' h => hFAdditional α μ μ' hμ h
      hFMeasurable := hFAux α
      hTAntitone := antitone_depthProfile _
      htNonneg := fun μ => (depthProfile_nonneg_le _ μ).1
      hTLeN2 := fun μ => (depthProfile_nonneg_le _ μ).2
      htZeroAbove := fun μ h => depthProfile_eq_zero_of_large _ (htA α) (h0 α) (by
        have e1 : β * Real.exp (P.g.K * P.g.η) ≤ β * (vr * vr) := mul_le_mul_of_nonneg_left hExpBound hβ.le
        have e2 : β * (vr * vr) = vr * j₀ := by rw [hGridLowerBound]; ring
        linarith only [e1, e2, h])
      hFLeT := fun μ h => hFLeT2 α μ h.1 h.2
      hJZeroPos := by positivity
      hJZeroLeRA := by
        have e1 := mul_le_mul_of_nonneg_right (hBounded α).1 ha0.le
        have e2 : 0 < j₀ := by positivity
        linarith only [e1, e2, hFourJLeA]
      hParameterBound7 := by linarith only [hTwoLeVr]
      top_le := le_rfl }
  have hPrimeRealPos : ∀ Q : Nat.Primes, (0 : ℝ) < ((Q : ℕ) : ℝ) := fun Q => by exact_mod_cast Q.2.pos
  set S := (Finset.Icc ⌈8 * (4 * (c : ℝ)) * m⌉₊ ⌊Z⌋₊).subtype Nat.Prime with hS
  have hPrimeBounds : ∀ Q ∈ S, 32 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) ∧ ((Q : ℕ) : ℝ) ≤ Z := by
    intro Q hQ
    rw [hS, Finset.mem_subtype, Finset.mem_Icc] at hQ
    have e : 8 * (4 * (c : ℝ)) * m = 32 * c * m := by ring
    exact ⟨e ▸ (Nat.le_ceil _).trans (by exact_mod_cast hQ.1),
      (Nat.cast_le.2 hQ.2).trans (Nat.floor_le (by positivity))⟩
  obtain ⟨s, hsDef⟩ : ∃ s : Fin k → Nat.Primes → ℝ, ∀ α Q, s α Q =
      if β / T ≤ depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) then
        depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) else 0 := ⟨_, fun _ _ => rfl⟩
  have hDepthBounds : ∀ α (Q : Nat.Primes), 0 ≤ depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ∧
      depth (F α) (params α).depthProfile j₀ vr (r α * a / ((Q : ℕ) : ℝ)) ≤
        min (m * (r α * a / ((Q : ℕ) : ℝ))) (c * M) := fun α Q =>
    depth_nonneg_and_le_min (hD α) (div_pos (mul_pos (by linarith [(hBounded α).1]) ha0) (hPrimeRealPos Q))
  have hCMLeBetaT : (c : ℝ) * M ≤ β * T := P.depth_le
  have hs1 : ∀ α Q, s α Q = 0 ∨ β / T ≤ s α Q ∧ s α Q ≤ β * T := by
    intro α Q; rw [hsDef]; split_ifs with h
    · exact Or.inr ⟨h, ((hDepthBounds α Q).2.trans (min_le_right _ _)).trans hCMLeBetaT⟩
    · exact Or.inl rfl
  have hs0 : ∀ α Q, 0 ≤ s α Q := by
    intro α Q; rw [hsDef]; split_ifs
    exacts [(hDepthBounds α Q).1, le_rfl]
  have hsLeTwoMAOverQ : ∀ α Q, s α Q ≤ 2 * m * a / ((Q : ℕ) : ℝ) := by
    intro α Q; rw [hsDef]; split_ifs
    · have h := (hDepthBounds α Q).2.trans (min_le_left _ _)
      have hr : (m : ℝ) * (r α * a / ((Q : ℕ) : ℝ)) = (m * r α * a) / ((Q : ℕ) : ℝ) := by ring
      rw [hr] at h
      have e1 := mul_le_mul_of_nonneg_left (hBounded α).2.1 (mul_pos hm0 ha0).le
      exact h.trans (div_le_div_of_nonneg_right (by linarith only [e1]) (hPrimeRealPos Q).le)
    · exact div_nonneg (by have e1 := mul_pos hm0 ha0; linarith only [e1]) (hPrimeRealPos Q).le
  have hPowLe : ∀ (Q : ℝ), 32 * (c : ℝ) * m ≤ Q → ∀ α, 16 * (β * Real.exp (hTauFixTwo α * P.g.η)) ≤
      Q * (β * Real.exp (iA α * P.g.η)) := fun Q hQ α =>
    sixteen_mul_top_le_mul_hi hc1 hm0 hmM ha0 (hBounded α).2.1 (hiAux α).1 (hHLocal α) hQ
  obtain ⟨p₀, hp₀⟩ := exists_residue_pair_of_split_prime (L := L) P.hqZeroSplit
  have hQs : ∀ Q ∈ P.Qs, Good L Q ∧ Q ≠ q₀ ∧ ((Q : ℕ) : ℝ) ≤ T ∧ ∀ α,
      3 * (β * Real.exp (hTauFixTwo α * P.g.η)) ≤ ((Q : ℕ) : ℝ) * (β * Real.exp (iA α * P.g.η)) := by
    intro Q hQ
    obtain ⟨hlo, hhi⟩ := P.hQRange5 Q hQ
    refine ⟨P.hQGood Q hQ, fun h => ?_, by linarith only [hhi, hFourZLeT], fun α => ?_⟩
    · rw [h] at hlo; linarith only [hlo, hDivMul]
    · have hPowAtAlpha := hPowLe _ (hThirtyTwoCMLeZ.trans hlo.le) α
      have : 0 ≤ β * Real.exp (hTauFixTwo α * P.g.η) := by positivity
      linarith only [hPowAtAlpha, this]
  have hPs : ∀ p ∈ frobeniusPairs σ S, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧
      w.supportedSet < (p.1.P : ℕ) ∧ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ T ∧
      (∀ α, 16 * (β * Real.exp (hTauFixTwo α * P.g.η)) ≤ (p.1.P : ℕ) * (β * Real.exp (iA α * P.g.η))) ∧
      p.1.P ∉ P.Qs := by
    intro p hp
    obtain ⟨hpS, hfr⟩ := (mem_frobeniusPairs σ S p).1 hp
    obtain ⟨h32, hPrimeLeZ⟩ := hPrimeBounds _ hpS
    refine ⟨hfr, ?_, (pow_le_pow_left₀ (by positivity) (by linarith only [hPrimeLeZ, hOneLeZ]) _).trans hFourZPowCardLeT,
      hPowLe _ h32, fun hmem => ?_⟩
    · have e1 : (m : ℝ) < 32 * c * m := by nlinarith only [hc1, hm0]
      have e2 : w.supportedSet ≤ ℓ := P.scale_le_S
      have hExpEqPow2 : ℓ ≤ m := P.hEllLeM3
      linarith only [e2, hExpEqPow2, e1, h32]
    · have := (P.hQRange5 _ hmem).1; linarith only [this, hPrimeLeZ]
  have hSuccFactorization : ∀ α, modulusPred (params α).n + 1 = w.m0 * (∏ Q ∈ P.Qs, (Q : ℕ)) * 2 ^ P.e (params α).n * P.v₁ :=
    fun α => by rw [hgq, P.hModulusProduct, P.hNZeroEq]
  have hModulusFactorization : ∀ α, P.commonModulus = (modulusPred (params α).n + 1) * 2 ^ (P.e (2 * m) - P.e (params α).n) := fun α => by
    rw [hgq]; exact hParamLower _ (hBounded α).2.2.1
  have hu : ∀ α, T ^ growthExponent3 * ((q₀ : ℕ) : ℝ) ^ ((((params α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) ≤
      ((2 ^ P.e (params α).n : ℕ) : ℝ) := fun α => by push_cast; exact P.hPowerLower5 _ (hBounded α).2.2.1
  have hv₁ : T ^ growthExponent3 ≤ (P.v₁ : ℝ) := by rw [P.hVOneEq]; exact Nat.le_ceil _
  have hN₀ : P.sc.Y ^ P.sc.n * (β * T) ^ (growthExponent3 * (P.sc.n + 2)) ≤ ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    rw [P.n_eq, ← P.hNZeroEq]; exact P.hNZeroLower
  have hCardLogModulusBound : (Fintype.card w.D : ℝ) * Real.log (P.commonModulus : ℝ) ≤ (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left P.hLogModulusLeMEllSq (by positivity)
  have hmPowPowLeBeta : ((m : ℝ) ^ c') ^ growthExponent3 ≤ β := by rw [← pow_mul]; exact P.hMPowLeBeta
  have hLogSumBound : 2 * (m : ℝ) ^ c' * a * Real.log (P.commonModulus : ℝ) + (m : ℝ) ^ c' * a * ℓ ^ c +
      (m : ℝ) ^ c' * m * M * ℓ ^ c ≤ P.sc.G := P.hDepthExpressionBound
  have hLogSuccLeLogModulus : ∀ α, Real.log (↑(modulusPred (params α).n) + 1) ≤ Real.log (P.commonModulus : ℝ) := fun α => by
    rw [hModulusPredCast]; exact (hParamAux _ (hBounded α).2.2.1).2
  have hLogSuccNonneg : ∀ α, 0 ≤ Real.log (↑(modulusPred (params α).n) + 1 : ℝ) := fun α => by
    rw [hModulusPredCast]; exact (hParamAux _ (hBounded α).2.2.1).1
  have hEllNonneg : (0 : ℝ) ≤ ℓ := by linarith [P.hTwoLeEll]
  have hEllPowNonneg : (0 : ℝ) ≤ ℓ ^ c := pow_nonneg hEllNonneg c
  have hX2 : 0 ≤ 2 * a * Real.log (P.commonModulus : ℝ) := mul_nonneg (by positivity) hLogModulusNonneg
  have hWeightedLogSumLe : ∑ α, r α * a * Real.log (↑(modulusPred (params α).n) + 1) ≤ k * (2 * a * Real.log (P.commonModulus : ℝ)) := by
    calc _ ≤ ∑ _α : Fin k, 2 * a * Real.log (P.commonModulus : ℝ) := Finset.sum_le_sum fun α _ =>
          mul_le_mul (mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le) (hLogSuccLeLogModulus α) (hLogSuccNonneg α) (by linarith)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hDA : ∑ α, r α * a * Real.log (↑(modulusPred (params α).n) + 1) + k * a * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle hX2
    have e2 := mul_le_mul_of_nonneg_right hkle (mul_nonneg ha0.le hEllPowNonneg : (0 : ℝ) ≤ a * ℓ ^ c)
    have hExpEqPow2 : 0 ≤ (m : ℝ) ^ c' * m * M * ℓ ^ c := mul_nonneg (by positivity) hEllPowNonneg
    linarith only [e1, e2, hExpEqPow2, hWeightedLogSumLe, hLogSumBound]
  have hProductLeG : (k : ℝ) * m * M * ℓ ^ c ≤ P.sc.G := by
    have e1 := mul_le_mul_of_nonneg_right hkle (mul_nonneg (by positivity) hEllPowNonneg : (0 : ℝ) ≤ m * M * ℓ ^ c)
    have e2 : 0 ≤ 2 * (m : ℝ) ^ c' * a * Real.log (P.commonModulus : ℝ) := mul_nonneg (by positivity) hLogModulusNonneg
    have hExpEqPow2 : 0 ≤ (m : ℝ) ^ c' * a * ℓ ^ c := mul_nonneg (by positivity) hEllPowNonneg
    linarith only [e1, e2, hExpEqPow2, hLogSumBound]
  have hBetaLeJ : β ≤ j₀ := by rw [hGridLowerBound]; nlinarith only [hTwoLeVr, hβ]
  have hBetaLeA : β ≤ a := by linarith only [hBetaLeJ, hFourJLeA, hβ]
  have hBetaDivTLeTwoA : β / T ≤ 2 * a := by
    have : β / T ≤ β := div_le_self hβ.le (by linarith only [hHundredLeT])
    linarith only [this, hBetaLeA, ha0]
  have hTwoALeBetaT : 2 * a ≤ β * T := by
    have := mul_le_mul_of_nonneg_left hKT hβ.le
    linarith only [this, hFourALeBetaExp, ha0]
  have hI := hineq w P.sc P.sc₁ P.g P.n₁ P.ω₁ P.T₁ P.e₁ P.τ₁ P.G₁ P.lo₁ P.Y₁ P.hGrowthScaleValid P.inv_T_le_eta σ q₀ p₀ hp₀
    P.hqZeroSplit P.hLogQBound5 (Fin k) (by rw [Fintype.card_fin]; exact hkle.trans P.hTPowBound5) P.Lp params iA hTauFixTwo
    P.K_le_two_L P.hExpLEtaBound (fun α => (hBounded α).2.2.2) h1 h0 (fun α => (hBounded α).2.2.1.trans_eq P.n_eq.symm) P.Qs hQs
    (fun α => 2 ^ P.e (params α).n) (fun α => 2 ^ (P.e (2 * m) - P.e (params α).n)) P.v₁ (fun α => modulusPred (params α).n + 1)
    P.commonModulus ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) hSuccFactorization hModulusFactorization hu hv₁ hN₀ hCardLogModulusBound P.hCardMLe stepA JB ((m : ℝ) ^ c') _ _
    ((m : ℝ) ^ 2)⁻¹ levelFamily hLevelFamily (one_le_pow₀ (by linarith)) hmPowPowLeBeta hDA hProductLeG (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [hTwoLeM]))) (frobeniusPairs σ S) hPs
    (fun α p => s α p.1.P) (fun p => 2 * m * a / ((p.1.P : ℕ) : ℝ)) (fun α p => hs1 α p.1.P)
    (fun α p => hsLeTwoMAOverQ α p.1.P) (fun p => div_nonneg (by positivity) (hPrimeRealPos _).le) (2 * a) hBetaDivTLeTwoA hTwoALeBetaT
    (fun α => le_of_eq_of_le (hHLocal α).symm (mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le))
  have hRAMulEqBetaExp : ∀ α, r α * a = P.g.β * Real.exp ((hTauFixTwo α : ℝ) * P.g.η) := hHLocal
  simp only [← hRAMulEqBetaExp, Fintype.card_fin] at hI
  let primeSum : Nat.Primes → ℝ := fun Q => ∑ α, ((P.g.intervalRect (iA α) (hTauFixTwo α)).cappedRectangleSumAboveCutoff (r α * a) (s α Q) (Q : ℕ) +
    ((params α).towerRect (iA α)).cappedRectangleSumAboveCutoff (P.g.β * Real.exp (iA α * P.g.η)) (s α Q) (Q : ℕ) -
    s α Q * Real.log (Q : ℕ))
  let HH : Nat.Primes → ℝ := fun Q => ∑ α, (3 * P.g.β / T + 10 ^ 4 * w.supportedSet ^ 2 * ((m : ℝ) ^ 2)⁻¹ *
    (2 * m * a / ((Q : ℕ) : ℝ)) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
    growthExponent3 * P.sc.n * Real.log (P.g.β * T) * (P.g.β * Real.exp (iA α * P.g.η)) / (Q : ℕ))
  have hI' : ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * primeSum Q ≤
      (∑ α, r α * a * Real.log (↑(modulusPred (params α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
        (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
        ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q +
        k * (10 ^ 4 * w.supportedSet ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) * Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
          Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := by
    have e1 := sum_frobenius_pairs_eq_share_sum w σ S primeSum
    have e2 := sum_frobenius_pairs_eq_share_sum w σ S HH
    calc _ = ∑ p ∈ frobeniusPairs σ S, w.logPrimeWeight p * primeSum p.1.P := e1.symm
      _ ≤ (∑ α, r α * a * Real.log (↑(modulusPred (params α).n) + 1) + k * a * ℓ ^ c) + k * m * M * ℓ ^ c -
          (1 - P.g.η) * Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) *
            ∑ α, (r α * a - P.g.β * Real.exp (iA α * P.g.η)) +
          ∑ p ∈ frobeniusPairs σ S, w.logPrimeWeight p * HH p.1.P +
          k * (10 ^ 4 * w.supportedSet ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * a) *
            Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) *
            Real.log ((∏ Q ∈ P.Qs, (Q : ℕ) : ℕ) : ℝ) + 2 * a + 10 * P.g.β) := hI
      _ = _ := by rw [e2] <;> rfl
  rw [← P.hNZeroEq] at hI'
  let primeDifference : Nat.Primes → ℝ := fun Q => quarticKernelIntegral ((m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (m : ℝ) ^ 2 -
    quarticKernelIntegral (vr * (m : ℝ) ^ 2 / ((Q : ℕ) : ℝ)) / (vr * (m : ℝ) ^ 2)
  let primeErrorSum : Nat.Primes → ℝ := fun Q => ∑ α, (4 * ((params α).n : ℝ) * (P.g.β * Real.exp (iA α * P.g.η)) /
    ((Q : ℕ) : ℝ) + P.g.β / T * Real.log (r α * a / P.g.β) + 4 * P.g.η * s α Q * (P.g.K * P.g.η)) +
    (k : ℝ) * (2 * ℓ ^ c + 100) * a / ((Q : ℕ) : ℝ)
  have hKappaNonneg : 0 ≤ kappa := le_trans (div_nonneg hm0.le hEllPowNonneg) hKappaLo
  have hKappaMulDivLeOne : kappa * j₀ / wd ≤ 1 := scale_ratio_le_one_of_le_base hc hTwoLeM (by positivity) hKappaLeHiMulEll
  have hg1 : ∀ Q ∈ S, (∑ α, r α) * kappa * a * (Real.log (Q : ℕ) * primeDifference Q) - Real.log (Q : ℕ) * primeErrorSum Q ≤
      Real.log (Q : ℕ) * primeSum Q := by
    intro Q hQ
    have hEightCMLeQ : 8 * (c : ℝ) * m ≤ ((Q : ℕ) : ℝ) := by
      have := (hPrimeBounds Q hQ).1; nlinarith only [this, hc1, hm0]
    have h := prime_weighted_tower_rect_estimate params iA hTauFixTwo P.K_le_two_L (fun α => (hBounded α).2.2.2) h1 h0 (r := r) (F := F)
      (m := (m : ℝ)) (c := (c : ℝ)) (M := M) (j₀ := j₀) (vr := vr) (w := wd) (a := a) (kappa := kappa)
      (B := ℓ ^ c) (top := vr * j₀) (ϑ := β / T) hD rfl rfl hHLocal hWdPos hm0 rfl hKappaNonneg hKappaMulDivLeOne hEllPowNonneg
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).1)
      (fun μ hμ => by rw [Fintype.card_fin]; exact (hsum μ hμ).2)
      (by rw [Fintype.card_fin]; linarith only [hn])
      {Q} (fun Q' hQ' α => by
        rw [Finset.mem_singleton.1 hQ']
        calc 4 * (r α * a) / ((Q : ℕ) : ℝ) ≤ 8 * a / (8 * c * m) :=
              div_le_div₀ (by linarith only [ha0])
                (by have e1 := mul_le_mul_of_nonneg_right (hBounded α).2.1 ha0.le; linarith only [e1])
                (by positivity) hEightCMLeQ
          _ = M / c := by rw [← hmM]; field_simp
          _ ≤ _ := (hiAux α).1)
      (div_nonneg hβ.le (by linarith only [hHundredLeT])) s
      (fun α Q' _ => by
        rw [hsDef]; split_ifs with h
        exacts [Or.inl rfl, Or.inr ⟨rfl, (not_le.1 h).le⟩])
    erw [Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
    rw [Fintype.card_fin] at h
    exact h
  have hWeightBounds : ∀ Q : Nat.Primes, 0 ≤ frobeniusShare L σ (Q : ℕ) ∧ frobeniusShare L σ (Q : ℕ) ≤ 1 :=
    fun Q => frobenius_share_mem_unit_interval σ _
  have hWeightedDifference : (∑ α, r α) * kappa * a * ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * primeDifference Q -
      ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * primeErrorSum Q ≤
      ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * primeSum Q := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun Q hQ => ?_
    have h := mul_le_mul_of_nonneg_left (hg1 Q hQ) (hWeightBounds Q).1
    calc _ = frobeniusShare L σ (Q : ℕ) * ((∑ α, r α) * kappa * a * (Real.log (Q : ℕ) * primeDifference Q) -
          Real.log (Q : ℕ) * primeErrorSum Q) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have hWeightedHHSumLe : ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * HH Q ≤
      ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) * ∑ α, (3 * P.g.β / T +
        10 ^ 4 * w.supportedSet ^ 2 * ((m : ℝ) ^ 2)⁻¹ * (2 * m * a / ((Q : ℕ) : ℝ)) *
          Real.sqrt ((Fintype.card w.D : ℝ) * (m * ℓ ^ 2)) + 3 * P.g.η * s α Q +
        growthExponent3 * (2 * m) * ℓ * (P.g.β * Real.exp (iA α * P.g.η)) / ((Q : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun Q _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_)
      (mul_nonneg (hWeightBounds Q).1 (Real.log_natCast_nonneg _))
    have hn2 : ((P.sc.n : ℕ) : ℝ) = 2 * m := by rw [P.n_eq]; push_cast; ring
    rw [hn2]
    have hl : Real.log (P.g.β * T) ≤ ℓ := P.hLogBetaLe2
    gcongr
  have hX := quartic_prime_sum_le_tail_add_error (c := 4 * (c : ℝ)) (m := (m : ℝ)) (vr := vr) (Z := Z)
    (sh := frobeniusShare L σ) (by positivity) (by linarith only [hTwoLeM]) (by positivity) (fun p => frobenius_share_mem_unit_interval σ p)
  obtain ⟨primeWitness, hPrimeWitness⟩ := sum_log_primes_le2 ⌈8 * (4 * (c : ℝ)) * m⌉₊ hOneLeZ
  have hS0 : ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) ≤ 2 * T := by
    refine le_trans (Finset.sum_le_sum fun Q _ => mul_le_of_le_one_left (Real.log_natCast_nonneg _)
      (hWeightBounds Q).2) ?_
    linarith only [primeWitness, hZT]
  have hS1 : ∑ Q ∈ S, frobeniusShare L σ (Q : ℕ) * Real.log (Q : ℕ) / ((Q : ℕ) : ℝ) ≤ 2 * ℓ + 2 := by
    refine le_trans (Finset.sum_le_sum fun Q _ => div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (Real.log_natCast_nonneg _) (hWeightBounds Q).2) (hPrimeRealPos Q).le) ?_
    linarith only [hPrimeWitness, hLogBound]
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast hModulusAux
  have hLogNZeroNonneg : 0 ≤ Real.log (P.N₀ : ℝ) := Real.log_nonneg hN1
  have hSumLe : ∑ α, r α * a * Real.log (↑(modulusPred (params α).n) + 1) + k * a * ℓ ^ c ≤
      ∑ α, r α * a * (Real.log (P.N₀ : ℝ) + (((params α).n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) /
        (Fintype.card w.D : ℝ) + (2 * (growthExponent3 : ℝ) + 3) * ℓ) + k * a * ℓ ^ c := by
    refine add_le_add (Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left ?_
      (mul_nonneg (by linarith only [(hBounded α).1]) ha0.le)) le_rfl
    rw [hModulusPredCast]; exact hParamUpper _ (hBounded α).2.2.1
  have hLogQZeroNonneg : 0 ≤ Real.log ((q₀ : ℕ) : ℝ) := Real.log_nonneg hOneLeQ
  refine (ErrorAggregation.prime_sum_le_aggregate_error (Ps := S) (sh := fun Q => frobeniusShare L σ (Q : ℕ)) (r := r)
    (n := fun α => ((params α).n : ℝ)) (E := fun α => P.g.β * Real.exp (iA α * P.g.η))
    (hi := fun α => P.g.β * Real.exp (iA α * P.g.η)) (s := s) (f := primeDifference) (kappa := kappa) (a := a) (m := m)
    (ℓ := ℓ) (β := P.g.β) (T := T) (η := P.g.η) (K := P.g.K) (z := (Fintype.card w.D : ℝ) * (m * ℓ ^ 2))
    (lq := Real.log ((q₀ : ℕ) : ℝ)) (d := Fintype.card w.D) (ce := growthExponent3) (supportedSet := w.supportedSet)
    (lambdaNNReal := Real.log (P.N₀ : ℝ)) hc hkReal P.hTwoLeEll P.hEllLeM3 hKappaLo ha0 hβ hBetaLeA hmLeT
    (fun α => ⟨(hBounded α).1, (hBounded α).2.1⟩) (fun α => ⟨by positivity, by exact_mod_cast (hBounded α).2.2.1⟩) hn
    (fun α => ⟨by positivity, ((hiAux α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α => ⟨by positivity, ((hiAux α).2).trans_eq (by rw [← hmM]; field_simp)⟩)
    (fun α Q => ⟨hs0 α Q, hsLeTwoMAOverQ α Q⟩) hWeightBounds hη.le hLevelAux (by positivity) hKEtaLeTwoEll (by positivity) hzLeMEllPow hOneLeCardD hLogQZeroNonneg hlq
    (by positivity) hConstantNonneg2 P.scale_le_S hLogNZeroNonneg hLevelParam hS0 hS1 hSumLe (show (k : ℝ) * m * M * ℓ ^ c ≤ k * a * ℓ ^ c from le_of_eq (by rw [← hmM] <;> ring)) ?_ hX hY).trans
    (le_of_eq (by ring))
  exact hWeightedDifference.trans (hI'.trans (add_le_add (add_le_add le_rfl hWeightedHHSumLe) le_rfl))

end ZeroEstimates.Field.Quantitative2
