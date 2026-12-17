/- Reading edition
Shows harmonic balance yields log(β·G) ≤ T, and states the Galois version of the main band
estimate assembling height, combination and perturbation hypotheses.
-/

module
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport
public import P.AuxiliaryBounds.B.BalancedWitnessPowerRescaling
public import P.AuxiliaryBounds.C.CompositeModulusPrimeDataPart2
public import P.AuxiliaryBounds.C.CompositeModulusArithmeticLemmas
public import P.AuxiliaryBounds.C.CompositeModulusPathApproximations
public import P.AuxiliaryBounds.L.LocalHeightAdjustmentAndCentering
public import P.AuxiliaryBounds.F.FiniteBasicStepRegularity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field


theorem CompositeModulusPathBounds.log_beta_G_le_T {s₀ : InfiniteDepthScaling} {g : ExtendedGridPoint} {c₁ : ℕ} (hc₁ : 100 ≤ c₁) (hr : ScalingGridBounds c₁ s₀ g) :
    Real.log (g.β * s₀.G) ≤ s₀.T := by
  have hT : (100 : ℝ) ≤ s₀.T := s₀.hundred_le_T
  have hGPos14 : 0 < s₀.G := by linarith [s₀.threshold_le_half]
  have hBetaPos5 : 0 < g.β := g.beta_pos
  have hΛ : (g.β * s₀.T) ^ c₁ ≤ s₀.Y ^ 2 := hr.2.2.2.2.2.1.trans s₀.Lambda_le_Y_sq
  have hYPos4 : 0 < s₀.Y := by linarith [s₀.seven_le_Y]
  have h1 := Real.log_le_log (pow_pos (mul_pos hBetaPos5 (by linarith)) c₁) hΛ
  rw [Real.log_pow, Real.log_pow, Real.log_mul hBetaPos5.ne' (by linarith)] at h1
  push_cast at h1
  have hLogTNonneg : 0 ≤ Real.log s₀.T := Real.log_nonneg (by linarith)
  have hY := s₀.log_Y_le_T
  have hc : (100 : ℝ) ≤ c₁ := by exact_mod_cast hc₁
  have hLogDiv := s₀.twenty_log_ratio_le
  rw [Real.log_div hGPos14.ne' s₀.tPowInvPos.ne'] at hLogDiv
  have he1 : s₀.e ≤ 1 := le_trans s₀.power_bound (by rw [div_le_one (by linarith)]; linarith)
  have he : Real.log s₀.e ≤ 0 := Real.log_nonpos s₀.tPowInvPos.le he1
  rw [Real.log_mul hBetaPos5.ne' hGPos14.ne']
  have hCLogNonneg : 0 ≤ (c₁ : ℝ) * Real.log s₀.T := mul_nonneg (by positivity) hLogTNonneg
  have hLogBetaLe : 100 * Real.log g.β ≤ 2 * s₀.T := by
    rcases le_or_gt 0 (Real.log g.β) with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hc hb]
    · linarith
  linarith

theorem exists_main_band_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L)
    (hC : CombinedHeightEstimate L) (hR : PerturbationDistanceBound L) (hAuxBound13 : TruncatedRectangleEstimate L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → w.HasBalancedWitness c sc g → sc.T⁻¹ ≤ g.η →
    ∀ (σ : L ≃ₐ[ℚ] L) (q₀ : Nat.Primes) (p₀ : Place2 L), p₀.1.P = q₀ → (q₀ : ℕ) ∈ splitPrimes L →
      (q₀ : ℝ) ≤ sc.T →
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Fintype.card κ : ℝ) ≤ sc.T →
    ∀ (Lp : ℕ) (hConstants2 : κ → TowerConstants2 g Lp) (iA tA : κ → ℕ), g.K ≤ 2 * Lp →
      Real.exp (Lp * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, Lp ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1) → (∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0) →
      (∀ α, (hConstants2 α).n ≤ sc.n) →
    let d : ℝ := Fintype.card w.D
    let hi : κ → ℝ := fun α => g.β * Real.exp (iA α * g.η)
    let top : κ → ℝ := fun α => g.β * Real.exp (tA α * g.η)
    ∀ (Qs : Finset Nat.Primes),
      (∀ Q ∈ Qs, Good L Q ∧ Q ≠ q₀ ∧ (Q : ℝ) ≤ sc.T ∧ ∀ α, 3 * top α ≤ Q * hi α) →
    let N₀ : ℕ := ∏ Q ∈ Qs, (Q : ℕ)
    ∀ (u v' : κ → ℕ) (v₁ : ℕ) (targetModulus : κ → ℕ) [∀ α, NeZero (targetModulus α)] (commonModulus : ℕ) [NeZero commonModulus] (z : ℝ),
      (∀ α, targetModulus α = w.m0 * N₀ * u α * v₁) → (∀ α, commonModulus = targetModulus α * v' α) →
      (∀ α, sc.T ^ c * (q₀ : ℝ) ^ ((((hConstants2 α).n : ℝ) + 1) / d) ≤ u α) → sc.T ^ c ≤ (v₁ : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ N₀ →
      d * Real.log commonModulus ≤ z → z ≤ sc.T →
    ∀ (weightsA : ∀ α, w.VanishingWeights sc₁ 1 (targetModulus α) (g.bandIndicatorProfile (iA α) (tA α)))
      (JB : ∀ α, w.VanishingWeights sc σ commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α))) (R heightA heightB ε : ℝ),
      w.CombinedApproxBound weightsA R heightA ε → w.CombinedApproxBound JB R heightB ε → 1 ≤ R → R ^ c ≤ g.β → heightA ≤ sc.G → heightB ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset (Place2 L)),
      (∀ p ∈ Ps, (∀ x : 𝓞 L, p.1.ι (σ • x) = p.1.ι x ^ (p.1.P : ℕ)) ∧ w.supportedSet < (p.1.P : ℕ) ∧
        ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ sc.T ∧ (∀ α, 16 * top α ≤ (p.1.P : ℕ) * hi α) ∧
        p.1.P ∉ Qs) →
    ∀ (s : κ → Place2 L → ℝ) (radius7 : Place2 L → ℝ),
      (∀ α p, s α p = 0 ∨ g.β / sc.T ≤ s α p ∧ s α p ≤ g.β * sc.T) → (∀ α p, s α p ≤ radius7 p) →
      (∀ p, 0 ≤ radius7 p) →
    ∀ a₂ : ℝ, g.β / sc.T ≤ a₂ → a₂ ≤ g.β * sc.T → (∀ α, top α ≤ a₂) →
      ∑ p ∈ Ps, w.logPrimeWeight p * ∑ α,
          ((g.intervalRect (iA α) (tA α)).cappedRectangleSumAboveCutoff (top α) (s α p) p.1.P +
            ((hConstants2 α).towerRect (iA α)).cappedRectangleSumAboveCutoff (hi α) (s α p) p.1.P - s α p * Real.log (p.1.P : ℕ)) ≤
        heightA + heightB - (1 - g.η) * Real.log N₀ * ∑ α, (top α - hi α) +
          ∑ p ∈ Ps, w.logPrimeWeight p * ∑ α, (3 * g.β / sc.T + 10 ^ 4 * w.supportedSet ^ 2 * ε * radius7 p * Real.sqrt z +
            3 * g.η * s α p + c * sc.n * Real.log (g.β * sc.T) * hi α / (p.1.P : ℕ)) +
          Fintype.card κ * (10 ^ 4 * w.supportedSet ^ 2 * ε * a₂ * Real.sqrt z * Real.log N₀ + a₂ + 10 * g.β) := by
  classical
  obtain ⟨auxiliaryOffset, hConstraint⟩ := CompositeModulusData.exists_aux_offset hC
  obtain ⟨cG, hCGSpec⟩ := CompositeModulusData.exists_bounded_composite_approximants hH hR hAuxBound13
  obtain ⟨c₁, hExponentLe, hCGLeCOne, hc₁⟩ : ∃ c₁ : ℕ, auxiliaryOffset ≤ c₁ ∧ cG ≤ c₁ ∧ 100 ≤ c₁ :=
    ⟨auxiliaryOffset + cG + 100, by omega, by omega, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = 20 * c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨c', hI'⟩ := exists_balanced_witness_pow_rescale L c₁ 20 (by omega) (by norm_num)
  obtain ⟨c'', hCSpec⟩ := exists_balanced_witness_pow_rescale L c₁ k (by omega) (by omega)
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 1000 * (auxiliaryOffset + 2) * (k + 2) * (c₁ + 2) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = k * c₁ := ⟨_, rfl⟩
  refine ⟨c' + c'' + A + B + 20 * c₁ + 2, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY hBalance hη σ q₀ p₀ hp₀ hMemU0 hq₀ κ _ _ hκ Lp hConstants2 iA tA hK hLEtaBound hiAux
    hBaseChange3 hfEvalNe hTilesNLe d hi top Qs hQs N₀ u v' v₁ targetModulus _ commonModulus _ z hPos27 hQLe hu hv₁ hN₀ hz hzBound3 weightsA JB R heightA heightB ε hA3 hBControl
    hR1 hRPowLe hDA hHeightSum hε0 hkAux4 Ps hPs s radius7 hs hSupWeight hSupNonneg3 a₂ ha₂ hStepAux12 htop
  have hBoundA : 1000 * (auxiliaryOffset + 2) * (k + 2) * (c₁ + 2) ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hA]; omega
  have hBoundB : k * c₁ + 1 ≤ c' + c'' + A + B + 20 * c₁ + 2 := by rw [← hB]; omega
  obtain ⟨sc', hScSpec⟩ := hI' w sc g (Setup2.HasBalancedWitness.mono w (by omega) hBalance)
  obtain ⟨innerScale, hBaseScale2⟩ := hCSpec w sc g (Setup2.HasBalancedWitness.mono w (by omega) hBalance)
  have hLogYLe : ∀ s₀ : InfiniteDepthScaling, Real.log s₀.Y ≤ s₀.T := fun s₀ => by
    have h0 := s₀.depthBound2
    have hn : (1 : ℝ) ≤ s₀.n := by exact_mod_cast s₀.one_le_n
    have hYPos4 : 0 ≤ Real.log s₀.Y := Real.log_nonneg (by linarith [s₀.seven_le_Y])
    have h2 := mul_le_mul_of_nonneg_right hn hYPos4
    linarith
  let scOne : InfiniteDepthScaling := { sc' with n := 1, one_le_n := le_rfl, depthBound2 := by simpa using hLogYLe sc' }
  let baseUnit : InfiniteDepthScaling := { innerScale with n := 1, one_le_n := le_rfl, depthBound2 := by simpa using hLogYLe innerScale }
  have hOneLeT : (1 : ℝ) ≤ sc'.T := by linarith [sc'.hundred_le_T]
  have hN1 : (1 : ℝ) ≤ sc'.T ^ c₁ := one_le_pow₀ hOneLeT
  let D : CompositeModulusData w (c' + c'' + A + B + 20 * c₁ + 2) c₁ k κ targetModulus commonModulus :=
    { sc := sc, sc₁ := sc₁, g := g, n₁ := h1, ω₁ := hω, T₁ := hT, e₁ := he, τ₁ := hτ, G₁ := hG, lo₁ := hlo,
      Y₁ := hY, compat13 := hBalance, inv_T_le_eta := hη, σ := σ, q₀ := q₀, p₀ := p₀, hPrimeEqQZero := hp₀, hqZeroSplit := hMemU0,
      hLogQBound5 := hq₀, card_le := hκ, Lp := Lp, hConstants2 := hConstants2, iA := iA, tA := tA, K_le_two_L := hK, hExpLEtaBound := hLEtaBound,
      tiles := hiAux, hTilesOneOnInterval := hBaseChange3, hTilesZeroAbove := hfEvalNe, hTilesNLe2 := hTilesNLe, Qs := Qs, hQsSpec := hQs, u := u, v' := v',
      v₁ := v₁, z := z, hModulusProduct := hPos27, hQFactorization := hQLe, hPowerLower5 := hu, hTPowLeVOne := hv₁, hNZeroLower := hN₀, hCardMulLogQLeZ := hz,
      hZLeT5 := hzBound3, weightsA := weightsA, JB := JB, R := R, heightA := heightA, heightB := heightB, ε := ε, hAControl := hA3, hBControl2 := hBControl,
      one_le_radius2 := hR1, hRPowLeBeta := hRPowLe, hHeightALeG := hDA, hHeightBLeG := hHeightSum, hEpsNonneg2 := hε0, eps_le_one := hkAux4, Ps := Ps,
      hPsSpec := hPs, s := s, radius7 := radius7, hWeightRange := hs, hLeSupWeight := hSupWeight, hSupWeightNonneg := hSupNonneg3, a₂ := a₂,
      hATwoLower := ha₂, hATwoUpper := hStepAux12, hBetaExpLeATwo := htop, sc' := sc', scaleAPrime := scOne, innerScale := innerScale, unitScale := baseUnit,
      inner' := hScSpec, hInnerScale := hBaseScale2, n₁' := rfl, ω₁' := rfl, T₁' := rfl, e₁' := rfl, τ₁' := rfl,
      scOne_G_eq := rfl, hLoPrimeEq2 := rfl, Y₁' := rfl, hNEqOne := rfl, hOmegaEq5 := rfl, hTEq6 := rfl, hEEq3 := rfl, hTauEq5 := rfl,
      hGEq14 := rfl, hLoEq2 := rfl, hYEq6 := rfl, N := ⌈sc'.T ^ c₁⌉₊,
      hNPos8 := Nat.ceil_pos.mpr (by linarith), pow_le_count := Nat.le_ceil _,
      count_le_pow_add_one := (Nat.ceil_lt_add_one (by linarith)).le }
  obtain ⟨E, -, -, hE, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_disjoint_uniform_copy (κ × Fin D.N → ResidueVector w.D commonModulus) ∅
  let X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus := fun i o => E o i
  have hX : Uniform2 fun o i => X i o := hE
  obtain ⟨pointA, pointB, hyA, hdBound, hNondegAux, hyMem, hBBound, hJointNondeg⟩ := hConstraint D hExponentLe (by omega) X hX
  obtain ⟨ŷ, cellAssignment, thetaAux, _, Z, fibreInterpInt, hZSpec, hZAuxSpec, hZEstimate, hEZero, hS1, hS2, hSBound, hSExists, hcap, hip, hNormBound⟩ :=
    hCGSpec D hCGLeCOne (by omega) hBoundB X hX
  obtain ⟨B₁, B₂, hBOneNonneg, hB₁, hB2Nonneg, hB₂, hΦ₁, hΦ₂, hLeFloor⟩ := CompositeModulusPathBounds.exists_eventually_reindex_sequence D hc₁ (by omega) hX
  have hOneLeT2 : (1 : ℝ) ≤ D.innerScale.T := by linarith [D.innerScale.hundred_le_T]
  have hOneLeWidth : 1 ≤ w.supportedSet := by
    obtain ⟨-, -, m₀, -, -, hm0, hM0Aux, -⟩ := hBalance.2.2.1
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm0
    linarith
  have hOneLeScT : (1 : ℝ) ≤ D.sc'.T := hOneLeT
  have hNLeReal : (1 : ℝ) ≤ D.N := by exact_mod_cast D.hNPos8
  set R₁ : ℝ := (D.N * D.R * D.sc'.T) ^ auxiliaryOffset with hR₁
  have hOneLeR1 : 1 ≤ R₁ :=
    one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNLeReal D.one_le_radius2) hOneLeScT)
  set upperThreshold : ℝ := max R₁ (D.innerScale.T ^ (c₁ + 110)) with hRs
  set expansionBound : ℝ := max (max (D.N * D.heightA + R₁) (D.N * D.heightB + R₁)) (D.g.β * D.innerScale.T ^ c₁) with hBsDef
  have hWeightNonneg : 0 ≤ D.heightA := CombinedApproxBound.nonneg2 w D.hAControl
  have hOtherWeightNonneg : 0 ≤ D.heightB := CombinedApproxBound.nonneg2 w D.hBControl2
  have hOneLeUpper : 1 ≤ upperThreshold := le_max_of_le_left hOneLeR1
  have hTPowBound : ∀ j : ℕ, 0 ≤ D.innerScale.T ^ j := fun j => pow_nonneg (by linarith) j
  have hBetaPos5 : 0 ≤ D.g.β := D.g.beta_pos.le
  have hUpperLe : upperThreshold ≤ R₁ + D.innerScale.T ^ (c₁ + 110) :=
    max_le (le_add_of_nonneg_right (hTPowBound _)) (le_add_of_nonneg_left (by linarith))
  have hExpNonneg : 0 ≤ expansionBound := le_max_of_le_right (mul_nonneg hBetaPos5 (hTPowBound _))
  have hExpLe : expansionBound ≤ D.N * D.sc.G + R₁ + D.g.β * D.innerScale.T ^ c₁ := by
    have hA' := mul_le_mul_of_nonneg_left D.hHeightALeG (Nat.cast_nonneg D.N)
    have hB' := mul_le_mul_of_nonneg_left D.hHeightBLeG (Nat.cast_nonneg D.N)
    have hBetaTPowNonneg := mul_nonneg hBetaPos5 (hTPowBound c₁)
    have hGPos14 : 0 ≤ (D.N : ℝ) * D.sc.G := mul_nonneg (Nat.cast_nonneg _) (by linarith [D.sc.hundred_le_T, D.sc.threshold_le_half])
    refine max_le (max_le ?_ ?_) ?_ <;> linarith
  have hMono : ∀ {x : w.W.M.F} {R₀ B₀ e R₂ B₃ : ℝ}, w.PathApproximation x R₀ B₀ e → R₀ ≤ R₂ → B₀ ≤ B₃ →
      w.PathApproximation x R₂ B₃ e := fun ⟨y, hy, hd⟩ hR hB => ⟨y, hy.mono hR hB, hd⟩
  have hδ : (0 : ℝ) < (D.innerScale.T ^ 20)⁻¹ := inv_pos.mpr (pow_pos (by linarith) _)
  have hδ1 : (D.innerScale.T ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT2)
  have hρ : (0 : ℝ) < (⌈D.innerScale.T ^ 10⌉₊ : ℝ) := Nat.cast_pos.mpr (Nat.ceil_pos.mpr (pow_pos (by linarith) _))
  have hLogNonneg : 0 ≤ Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hOneLeT2)
  have hTPowLe : D.innerScale.T ^ (c₁ + 110) ≤ 22 * upperThreshold + 56 := by
    have := le_max_right R₁ (D.innerScale.T ^ (c₁ + 110)); linarith
  have hTPowMono : D.innerScale.T ^ cG ≤ D.innerScale.T ^ (c₁ + 110) := pow_le_pow_right₀ hOneLeT2 (by omega)
  have hRatExists : ∃ S₁ : w.W.M.F, w.IsRat S₁ (22 * upperThreshold + 56)
      (2 * expansionBound + 2 * B₁ + 100 * w.supportedSet * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹)) ∧
      FinitelySupported S₁ ∧ dist S₁ cellAssignment ≤ (D.innerScale.T ^ 20)⁻¹ := by
    obtain ⟨S₁, hS₁, hSProp⟩ := hSExists
    refine ⟨S₁, hS₁.mono (by linarith) ?_, Ext.isFiniteBasic.finitely_supported hS₁.fin, hSProp⟩
    have h1 : D.g.β * D.innerScale.T ^ cG ≤ expansionBound :=
      le_max_of_le_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT2 hCGLeCOne) hBetaPos5)
    have h2 : 0 ≤ 100 * (w.supportedSet : ℝ) * upperThreshold * Real.log (100 * upperThreshold / (D.innerScale.T ^ 20)⁻¹) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hLogNonneg
    linarith
  have hFa : ∃ f : w.W.M.F, w.IsRat f (22 * upperThreshold + 56) B₂ ∧ FinitelySupported f ∧
      dist f ((⌈D.innerScale.T ^ 10⌉₊ : ℝ).toNNReal • D.jointPartitionElement X) ≤ (D.innerScale.T ^ 20)⁻¹ := by
    obtain ⟨f, hf, hFProp⟩ := hLeFloor
    exact ⟨f, hf.mono hTPowLe le_rfl, Ext.isFiniteBasic.finitely_supported hf.fin, hFProp⟩
  have hFirstLe : w.adjustedD (D.ν X) pointA ≤ D.N * (D.heightA - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
      ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ auxiliaryOffset := by simpa only [sub_sub] using hNondegAux
  have hSecondLe : w.adjustedD (D.ν X) pointB ≤ D.N * (D.heightB - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
      (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) -
        (D.g.β / D.sc'.T + 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z))) +
      (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ auxiliaryOffset := by simpa only [sub_sub] using hJointNondeg
  have hErrNonneg : 0 ≤ 4 * (w.supportedSet : ℝ) * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (mul_nonneg (by positivity) (add_nonneg D.hEpsNonneg2 (one_div_nonneg.mpr (by linarith))))
      (Real.sqrt_nonneg _)
  have hSqrtNonneg : 0 ≤ (D.innerScale.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N) :=
    mul_nonneg (inv_nonneg.mpr (hTPowBound 5)) (Real.sqrt_nonneg _)
  have hApproxY := D.composite_modulus_estimate hX (hyA.mono (le_max_left _ _) (le_max_of_le_left (le_max_left _ _)))
    (hyMem.mono (le_max_left _ _) (le_max_of_le_left (le_max_right _ _))) hFirstLe hSecondLe hdBound hBBound
    (hMono hΦ₁ (le_max_right _ _) le_rfl) (hMono hΦ₂ (le_max_right _ _) le_rfl) fibreInterpInt ⟨hZSpec, hZAuxSpec, hZEstimate⟩ hEZero
    ⟨hS1, hS2, hSBound⟩ hRatExists hFa hcap hip hNormBound hOneLeUpper hExpNonneg hBOneNonneg hB2Nonneg hδ hδ1 hδ hδ1 hρ hErrNonneg hSqrtNonneg
  have hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T := CompositeModulusPathBounds.log_beta_G_le_T hc₁ hScSpec.2.2.2.2.2.2.2.2.2.2.2.2.1
  exact D.composite_modulus_parameter_bounds (slotDegree := w.supportWeight (D.ν X)) hExponentLe (by omega) hBoundA rfl rfl (Nat.le_ceil _) hBOneNonneg hB₁ hB2Nonneg hB₂
    hSqrtNonneg le_rfl (ZeroEstimates.Field.Quantitative2.supportWeight_nonneg _) (D.supportWeight_le_sum hX) hG' (fun p hp α => D.composite_stage_bounds hp α)
    D.sum_logPrimeWeight_eq_log D.disjoint_primes hc₁ hOneLeUpper hUpperLe hExpNonneg hExpLe hApproxY

end ZeroEstimates.Field.Quantitative2
