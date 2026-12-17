/- Reading edition
Studies scaling and truncation of Gram-type profile energies, bounds interpolated norms
for a single pair, and assembles these into a saturated lift estimate for one paired
coordinate.
-/

module
public import P.Zeta.S.ShiftedCompanionEstimate
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.P.PairedConeInterpolationNorm
public import P.Zeta.T.TransferAmountGramBound
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.S.SchemeGeometricInputs
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

section Depth

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

private theorem isDecreasingProfile_smul {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, hPointwise, hVanish2⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hPointwise m μ) t.2
  · rw [Pi.smul_apply, hVanish2 m hm, _root_.smul_zero]

private theorem blockMinGram_smul (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    blockMinGram p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * blockMinGram p n a a := by
  simp only [blockMinGram, Finset.mul_sum, logInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [ZeroEstimates.cut2]
  by_cases hμ : μ ∈ admissibleWindow p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem gramPair_smul (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    pairBlockMinGram p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * pairBlockMinGram p n a c := by
  simp only [pairBlockMinGram, blockMinGram_smul, mul_add]

private theorem driftPair_smul (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    windowMomentDiff p n (σ • a) (σ • c) = (σ : ℝ) * windowMomentDiff p n a c := by
  simp only [windowMomentDiff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem blockMinGram_truncate {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile m a)
    (hc : IsDecreasingProfile m c) (k : ℕ) :
    blockMinGram p n (transferAmount k a c) (transferAmount k a c) = blockMinGram p m (transferAmount k a c) (transferAmount k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, hVanish⟩ := hc
  unfold blockMinGram
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have hMLeI : m ≤ i := by simpa using hi
  have h0 : transferAmount k a c i = 0 := by
    funext μ
    simp [transferAmount, hza i hMLeI, hVanish i hMLeI]
  simp [h0, ZeroEstimates.cut2, logInner]

private theorem interp_norm_sq_le (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    {m : ℕ} (hmn : m ≤ n) (ham : IsDecreasingProfile m a) (hCMeas2 : IsDecreasingProfile m c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : Uniform2 (pair2 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hEval13 : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (hHiLe4 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    norm2 (fibreInterp p N (fun v => pairedCone S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * pairBlockMinGram p n a c - 2 * N.card * σ * windowMomentDiff p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have hScaledA := isDecreasingProfile_smul ha σ
  have hScaledC := isDecreasingProfile_smul hc σ
  have hCardPos : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hSmulInterlace : ∀ m, ∀ μ ∈ admissibleWindow p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ admissibleWindow p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases hEval13 m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨hLoLeMu, hMuLeHi⟩ := hsupp m μ ha0
      have hALeOne : (a m μ : ℝ) ≤ 1 := by exact_mod_cast hOneLeA3 m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have hSigmaNonneg : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have hSigmaLeLo : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have hFourHiLe : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast hHiLe4
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ hCardPos]
        nlinarith
      · nlinarith
  have hScaledSupport : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have hShiftLift2 := TransferAmountGramBound.sq_mul_blockMinGram_transferAmount_le (p := p) (n := m) (fun m μ hμ => (hSmulInterlace m μ hμ).1) hlo hhi hScaledSupport
    (k := N.card) (by omega)
  rw [PairedConeInterpolation.paired_cone_interp_norm_sq_eq S hW hScaledA hScaledC hSmulInterlace N hk hd hE s, gramPair_smul, driftPair_smul,
    blockMinGram_truncate hmn (isDecreasingProfile_smul ham σ) (isDecreasingProfile_smul hCMeas2 σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrableOn_profile {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (has_transfer : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast hOneLeA3 m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (has_transfer m μ (fun h0 => h (by simp [h0])))

private theorem gramPair_eq_energy_of_support (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (has_transfer : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    pairBlockMinGram p n a c = crossEnergy n a a + crossEnergy n c c := by
  unfold pairBlockMinGram
  rw [block_min_gram_eq_of_window_support hW hlo has_transfer has_transfer, block_min_gram_eq_of_window_support hW hlo hcs hcs]

private theorem restricted_difference_eq_sub (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (hCMeas2 : ∀ m, Measurable (c m)) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (has_transfer : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    windowMomentDiff p n a c = totalProfileMass n a - totalProfileMass n c := by
  unfold windowMomentDiff totalProfileMass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hIntervalEq : admissibleWindow p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (admissibleWindow p) := hIntervalEq ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, integral_logMeasure_eq (p := p)]
  · rw [← integral_sub (integrableOn_profile ham hOneLeA3 has_transfer m) (integrableOn_profile hCMeas2 hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ admissibleWindow p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (hIntervalEq ▸ ⟨(has_transfer m μ h').1, lt_of_lt_of_le (has_transfer m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (hIntervalEq ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [hIntervalEq] at h
    exact h

end Rat

theorem single_pair_saturated_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : PairDecomposition Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, TransferCertificate.admissiblePoint ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ B : SampleDomain → Box Q, Uniform2 B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ totalSelfEnergy sc.n st - 2 * levelMassDrop e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨baseExponent, hShiftedEstimate⟩ := exists_threshold_support_fiber_bound c₁
  refine ⟨max baseExponent 1, fun c hc w sc g hSize hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk hKLeT hKCondition
    σ' hσ1 hSigmaLeLo hHiLe4 hΛ R hR1 hSqrtLe12 s hs1 hSLe5 B hB => ?_⟩
  have hBaseLeC : baseExponent ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hSize.2.2.2.1
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hTPowLeBetaTPow : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have hEval13 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.piBound ()
    have hH : 0 ≤ H := by linarith [hC.one_le_height_of_totalRadius_pos]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTPowLeBetaTPow hH) hQ
      _ ≤ _ := h
  have hShiftLift2 := hShiftedEstimate c hBaseLeC e J hν hk hKLeT hC.one_le_height_of_totalRadius_pos hKCondition hC.hLogHLe2 hEval13 σ' hσ1 hΛ R hR1 hSqrtLe12 s hs1 hSLe5 hSize.1.1 B hB
  have hgp := SchemeGeometricInputs.forMostGoodPrimes_inj_and_ne c hc1 sc g hSize ν hν hKLeT hC.one_le_height_of_totalRadius_pos hC.hLogHLe2 hKCondition s hs1 hSLe5
  obtain ⟨P, hPIn, ⟨h7, hinj, hsne⟩, hPrimeFormula⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hgp hShiftLift2)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hPBounds := sc.bounded2 P hPIn
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have hOneLeBetaT : 1 ≤ g.β * sc.T := by nlinarith
  have hBetaLeBetaTPow : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ hOneLeBetaT (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 hPBounds.2 _) (by positivity)) (hC.alphaBound2 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeBetaT)
    exact_mod_cast h1.trans h
  obtain ⟨E, hENondeg, hESpec⟩ := ZeroEstimates.exists_reduction_close (X := fun α o => B o α) hB hPQ
  have hTauESpec : Bounds5 sc.τ E (fun α => lift2 fun o => B o α) := by
    refine ⟨hENondeg, fun α => (hESpec α).trans ?_⟩
    have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hBetaTPowPos : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ hQPos]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using hBetaLeBetaTPow
      _ ≤ sc.τ * Q α := mul_le_mul hSize.1.2 (hQP α) (by positivity) (le_trans (by positivity) hSize.1.2)
  have hNuCastInjective : Function.Injective fun v => ((ν v : ℤ) : algClosureZMod P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : algClosureZMod P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (algClosureZMod P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have hEstimate := SchemeGeometricInputs.evaluation_eq_projective_specialization w P h7 e (fun α => (J α).toBoundedStep) hC.interlacedProfile ν σ' s hENondeg
  have hd := hPrimeFormula E hTauESpec hNuCastInjective hsK _ hEstimate.1
  rw [hEstimate.2] at hd
  set X := norm2 (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν) (SchemeGeometricInputs.hError w P h7 sc.n e st σ' E)
    (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have hXNonneg : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have hLoNonneg : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have hHiNonneg : (0 : ℝ) ≤ hi := by linarith
    have hCoeLo : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo hLoNonneg
    have hCoeHi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi hHiNonneg
    have hcard : (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices (P : ℕ) ν).card = k := AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.card_prime_projective_line hinj
    have hwit := interp_norm_sq_le (w.sys        P h7) w.uniform_zilber_pink_of_reduction (a := st (e.up ())) (c := st (e.lo ()))
      (J _).toBoundedStep (J _).toBoundedStep hC.depth (hC.toBoundedStep _) (hC.toBoundedStep _)
      (fun j μ _ => ⟨(hC.interlacedProfile () j  μ).1, (hC.interlacedProfile () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, hCoeLo]
        exact le_trans (by exact_mod_cast hσ1) hSigmaLeLo))
      (by rw [hCoeHi, hCoeLo]; exact hhi)
      (fun j μ h => by rw [hCoeLo, hCoeHi]; exact hs _ j μ h)
      (SchemeGeometricInputs.nondegenerate_pair_of_ne4                 hENondeg (SchemeGeometricInputs.up_ne_lo2 e))
      (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [hCoeLo]; exact hSigmaLeLo))
      (fun j μ => (hC.interlacedProfile () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, hCoeHi, hcard]
        exact hHiLe4))
      (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace (P : ℕ) s)
    have hLoLeP : sc.lo ≤ ((P : ℕ) : ℝ) := hPBounds.1
    rw [gramPair_eq_energy_of_support w.uniform_zilber_pink_of_reduction hLoLeP (J _).supp (J _).supp,
      restricted_difference_eq_sub w.uniform_zilber_pink_of_reduction hLoLeP (J _).toBoundedStep.1 (J _).toBoundedStep.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [hCoeHi] at hwit
    have hsq : totalSelfEnergy sc.n st = crossEnergy sc.n (st (e.up ())) (st (e.up ())) +
        crossEnergy sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold totalSelfEnergy
      rw [(SchemeGeometricInputs.univ_eq_up_lo_and_ne e).1,       Finset.sum_pair (SchemeGeometricInputs.univ_eq_up_lo_and_ne e).2]
    have hEdgeDiff : levelMassDrop e sc.n st = totalProfileMass sc.n (st (e.up ())) - totalProfileMass sc.n (st (e.lo ())) := by
      unfold levelMassDrop
      rw [Fintype.sum_unique]
    have hXSqLe : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * totalSelfEnergy sc.n st - 2 * ((k : ℝ) * σ') * levelMassDrop e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, hEdgeDiff]
      have : X ^ 2 = norm2 (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν)
          (fun v => pairedCone (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * totalSelfEnergy sc.n st - 2 * ((k : ℝ) * σ') * levelMassDrop e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   hXSqLe (by positivity)
      _ = _ := by
          field_simp
  · have h2 : norm2 ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).shiftIncrement (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν)
        (SchemeGeometricInputs.hError w P h7 sc.n e st σ' E) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [MetricCone.normOf_smul, ((w.core P).gram_norm_pushforward _ 0).2]
      push_cast
      rfl
    have h1 : norm2 ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B) =
        norm2 (w.A.restrictValue P ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v => shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B)) :=
      (ArithmeticModel.norm_reduce P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.restrictValue P ((TransferCertificate.averagedStructuralData hν (s, 1) σ' R fun v =>
      shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).shiftIncrement (fibreInterp (P : ℕ) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.threeBranchMatrices P ν)
        (SchemeGeometricInputs.hError w P h7 sc.n e st σ' E) (AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility.branchSpace P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + norm2 _ at h3
    rw [h2] at h3
    linarith

end ZetaTheory.ShearBlockAnalysis
