/- Reading edition
Combines band approximant existence, combined height estimates and perturbation distance
bounds to prove a summed logarithmic estimate over primes for band profiles with harmonic
balance.
-/

module
public import P.AuxiliaryBounds.I.IntervalAndTowerStepRepresentations
public import P.AuxiliaryBounds.H.HarmonicBalanceRescaling
public import P.AuxiliaryBounds.T.TowerScalingDistanceBound
public import P.AuxiliaryBounds.A.AdjustedHeightPairLowerBound
public import P.AuxiliaryBounds.R.RationalSubspaceRandomSumBound
public import P.AuxiliaryBounds.P.PrimeSieveConeEstimates
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.P.PaddedTensorPrimeEntropyBound
public import P.AuxiliaryBounds.E.EntropyAndNormBounds
public import P.AuxiliaryBounds.P.PrimeSumErrorBudgetInequalities
public import P.AuxiliaryBounds.E.EntropyErrorEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

theorem exists_main_band_estimate (hH : BandApproximantExists) (hC : CombinedHeightEstimate) (hR : PerturbationDistanceBound) :
    ∃ c : ℕ, ∀ (w : Setup2) (sc sc₁ : InfiniteDepthScaling) (g : ExtendedGridPoint),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → ScalingGridBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (hConstants2 : σ → TowerConstants2 g L) (iA tA : σ → ℕ), g.K ≤ 2 * L →
      Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      (∀ α, L ≤ iA α ∧ iA α ≤ tA α ∧ tA α ≤ g.K) →
      (∀ α i, iA α ≤ i → i < tA α → (hConstants2 α).hConstants2 i = 1) → (∀ α i, tA α ≤ i → (hConstants2 α).hConstants2 i = 0) →
      (∀ α, (hConstants2 α).n ≤ sc.n) →
    ∀ (n' : σ → ℕ) (b k : ℕ) (z : ℝ), (∀ α, (hConstants2 α).n ≤ n' α) → (∀ α, n' α + b ≤ k) →
      (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b → (∀ α, sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' α) →
      k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (targetModulus : σ → ℕ) [∀ α, NeZero (targetModulus α)] (commonModulus : ℕ) [NeZero commonModulus],
      (∀ α, targetModulus α = (q₀ : ℕ) ^ (n' α + b)) → commonModulus = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ commonModulus →
    ∀ (weightsA : ∀ α, w.VanishingWeights sc₁ (targetModulus α) (g.bandIndicatorProfile (iA α) (tA α)))
      (JB : ∀ α, w.VanishingWeights sc commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α))) (R baseBound9 gapBound ε : ℝ),
      w.CombinedApproxBound weightsA R baseBound9 ε → w.CombinedApproxBound JB R gapBound ε → 1 ≤ R → R ^ c ≤ g.β → baseBound9 ≤ sc.G → gapBound ≤ sc.G →
      0 ≤ ε → ε ≤ 1 →
    ∀ (Ps : Finset Nat.Primes), (∀ P ∈ Ps, (P : ℝ) ≤ sc.T) →
    ∀ (s : σ → Nat.Primes → ℝ) (radius7 : Nat.Primes → ℝ),
      (∀ α P, s α P = 0 ∨ g.β / sc.T ≤ s α P ∧ s α P ≤ g.β * sc.T) → (∀ α P, s α P ≤ radius7 P) →
      (∀ P, 0 ≤ radius7 P) →
      ∑ P ∈ Ps, Real.log P * ∑ α,
          ((g.intervalRect (iA α) (tA α)).cappedRectangleSumAboveCutoff (g.β * Real.exp (tA α * g.η)) (s α P) P +
            ((hConstants2 α).towerRect (iA α)).cappedRectangleSumAboveCutoff (g.β * Real.exp (iA α * g.η)) (s α P) P - s α P * Real.log P) ≤
        baseBound9 + gapBound + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
          (g.β / sc.T + 300 * ε * radius7 P * Real.sqrt z + radius7 P / sc.T) + Fintype.card σ * g.β := by
  obtain ⟨auxiliaryOffset, hConstraint⟩ := hC
  obtain ⟨cN, hName⟩ := exists_tower_scaling_bound hH hR
  obtain ⟨cI, hcISpec⟩ := exists_balanced_rescaling (auxiliaryOffset + 1) (by omega)
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℕ, c₀ = 200 * (auxiliaryOffset + 3) * (auxiliaryOffset + 3) := ⟨_, rfl⟩
  obtain ⟨c, hcZeroLe, hTwentyLeC, hcILe, hcNLe⟩ : ∃ c : ℕ, c₀ ≤ c ∧ 20 * auxiliaryOffset + 20 ≤ c ∧ cI ≤ c ∧ cN ≤ c :=
    ⟨c₀ + cI + cN + 20 * auxiliaryOffset + 20, by omega, by omega, by omega, by omega⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h1 hω hT he hτ hG hlo hY hBalance q₀ hq₀ σ _ _ hσ L hConstants2 iA tA hK hLEtaBound hiAux hBaseChange hTilesAux hTilesNLe
    n' b k z hn' hk hb hYBound28 hLogLe32 hzLeT targetModulus _ commonModulus _ hBasePos3 hModulusEq auxTerm weightsA JB R baseBound9 gapBound ε hA3 hReg2 hR1 hRPow hDA hGapLe3 hε0 hkAux4
    Ps hPs s radius7 hs hSLeSupWeight hSupWeightNonneg2
  rcases isEmpty_or_nonempty σ with hEmpty | hSigmaNonempty
  ·
    have hAZero := CombinedApproxBound.nonneg2 w hA3
    have hB0 := CombinedApproxBound.nonneg2 w hReg2
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, Fintype.card_eq_zero,
      Nat.cast_zero, zero_mul, add_zero]
    linarith
  have hcILe2 : cI ≤ c := by nlinarith
  have hcNLe2 : cN ≤ c := by nlinarith
  obtain ⟨sc', hPrimeOmega, hPrimeN, hPrimeM, h'Y, h'T, hPrimeScale, hPrimeG, hPrimeTau, h'e, hPrimeError, hPrimeLower, hPrimeUpper, hPrimeFinal⟩ :=
    hcISpec sc g (ScalingGridBounds.mono hcILe2 hBalance)
  obtain ⟨scOne, hOneOmega, hOneN, hOneM, hOneY, hOneT, hOneScale, hOneG, hOneTau, hOneE, hOneError, hOneLower, hOneUpper, hOneFinal⟩ :=
    hcISpec sc₁ g (ScalingGridBounds.mono hcILe2 (ScalingGridBounds.congr_of_fields_eq hBalance hω hT he hτ hlo hY))
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith only [sc.hundred_le_T]
  have hOneLeTPrime : (1 : ℝ) ≤ sc'.T := by rw [h'T]; exact one_le_pow₀ hOneLeT2
  have hOneLeTOne : (1 : ℝ) ≤ scOne.T := by rw [hOneT, hT]; exact one_le_pow₀ hOneLeT2
  have hTT' : sc.T ≤ sc'.T := by rw [h'T]; exact le_self_pow₀ hOneLeT2 (by norm_num)
  have hTLeTOne : sc₁.T ≤ scOne.T := by rw [hOneT, hT]; exact le_self_pow₀ hOneLeT2 (by norm_num)
  have hee' : sc.e ≤ sc'.e := le_trans (le_mul_of_one_le_left sc.tPowInvPos.le (one_le_pow₀ hOneLeTPrime)) hPrimeError
  have hELeEOne : sc₁.e ≤ scOne.e := le_trans (le_mul_of_one_le_left sc₁.tPowInvPos.le (one_le_pow₀ hOneLeTOne)) hOneError
  have hGG' : sc.G ≤ sc'.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc.hundred_le_T, sc.threshold_le_half]) (one_le_pow₀ hOneLeTPrime)) hPrimeLower
  have hGLeGOne : sc₁.G ≤ scOne.G :=
    le_trans (le_mul_of_one_le_left (by linarith only [sc₁.hundred_le_T, sc₁.threshold_le_half]) (one_le_pow₀ hOneLeTOne)) hOneLower
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT2) hBalance.2.2.2.1
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT2
  have hYNonneg : (0 : ℝ) ≤ sc.Y := by linarith only [sc.seven_le_Y]
  have hTwoLeCN : 2 ≤ c * (sc.n + 1) := le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := by omega
  have hScaleTen : ∀ x : ℝ, 0 ≤ x → 10 * x ≤ g.β⁻¹ * (x * (g.β * sc.T) ^ 2) := by
    intro x hx
    have hBetaPos : 0 < g.β := g.beta_pos
    have : g.β⁻¹ * (x * (g.β * sc.T) ^ 2) = x * (g.β * sc.T ^ 2) := by field_simp
    rw [this]
    have hTSqLarge : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith only [sc.hundred_le_T]
    have hTenLeBetaTSq : (10 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith only [hOneLeBeta, hTSqLarge]
    nlinarith only [hx, hTenLeBetaTSq, mul_le_mul_of_nonneg_left hTenLeBetaTSq hx]
  have hModulusBound : 10 * sc'.Y ^ sc'.n ≤ sc'.τ * commonModulus := by
    rw [h'Y, hPrimeN]
    calc 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc.T) ^ 2) := hScaleTen _ (pow_nonneg hYNonneg _)
      _ ≤ g.β⁻¹ * commonModulus := by
          gcongr
          exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT hTwoLeCN) (pow_nonneg hYNonneg _)) auxTerm
      _ ≤ sc'.τ * commonModulus := by gcongr
  have hConstEq : ∀ α, (targetModulus α : ℝ) = (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := fun α => by
    rw [hBasePos3 α]; push_cast; ring
  have hConstLower : ∀ α, sc.Y * (g.β * sc.T) ^ 2 ≤ targetModulus α := fun α => by
    rw [hConstEq α]
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ (c) := le_self_pow₀ hOneLeBetaMulT (by omega)
    have h2 := le_trans h1 hb
    have h3 := hYBound28 α
    calc sc.Y * (g.β * sc.T) ^ 2 = (sc.Y * (g.β * sc.T)) * (g.β * sc.T) := by ring
      _ ≤ (sc.Y * (g.β * sc.T) ^ (c)) * (q₀ : ℝ) ^ b := by
          gcongr
      _ ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b := by gcongr
  have hConstBound : ∀ α, 10 * scOne.Y ^ scOne.n ≤ scOne.τ * targetModulus α := fun α => by
    rw [hOneY, hOneN, h1, hY, pow_one]
    calc 10 * sc.Y ≤ g.β⁻¹ * (sc.Y * (g.β * sc.T) ^ 2) := hScaleTen _ hYNonneg
      _ ≤ g.β⁻¹ * targetModulus α := by gcongr; exact hConstLower α
      _ ≤ scOne.τ * targetModulus α := by gcongr
  have hA' : ∀ α, ∃ J' : w.VanishingWeights scOne (targetModulus α) (g.bandIndicatorProfile (iA α) (tA α)), J'.Y = (weightsA α).Y := fun α =>
    Setup2.VanishingWeights.of_le_params w (weightsA α) hOneOmega hOneN hOneM hOneY hTLeTOne hELeEOne hGLeGOne hOneScale (hConstBound α)
  choose chosenA2 hLogJacMem using hA'
  have hB' : ∀ α, ∃ J' : w.VanishingWeights sc' commonModulus ((hConstants2 α).truncatedDifferenceProfile (iA α)), J'.Y = (JB α).Y := fun α =>
    Setup2.VanishingWeights.of_le_params w (JB α) hPrimeOmega hPrimeN hPrimeM h'Y hTT' hee' hGG' hPrimeScale hModulusBound
  choose chosenB2 hNonemptyModels using hB'
  have hSA : ∀ α, ∃ J' : w.VanishingWeights scOne (targetModulus α) (g.intervalRect (iA α) (tA α)).toBoundedStep, J'.Y = (weightsA α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := Setup2.VanishingWeights.exists_of_weights_eq w (chosenA2 α) (g.intervalRect_toBoundedStep (hiAux α).2.2).symm
    exact ⟨J', hJ'.trans (hLogJacMem α)⟩
  choose chosenA3 hAControlAux using hSA
  have hSB : ∀ α, ∃ J' : w.VanishingWeights sc' commonModulus ((hConstants2 α).towerRect (iA α)).toBoundedStep, J'.Y = (JB α).Y := fun α => by
    obtain ⟨J', hJ'⟩ := Setup2.VanishingWeights.exists_of_weights_eq w (chosenB2 α)
      ((hConstants2 α).towerRect_toBoundedStep (le_trans (hiAux α).2.1 (hiAux α).2.2)).symm
    exact ⟨J', hJ'.trans (hNonemptyModels α)⟩
  choose chosenB3 hChosenSpec2 using hSB
  set N : ℕ := ⌈sc'.T ^ auxiliaryOffset⌉₊ with hN
  obtain ⟨E, -, -, hE, -⟩ := exists_disjoint_uniform_copy (σ × Fin N → ZMod commonModulus) ∅
  set paddedTensor : σ × Fin N → SampleDomain → ZMod commonModulus := fun k ω => E ω k with hLc
  have hNondeg : Uniform2 fun ω k => paddedTensor k ω := hE
  set Ω : σ → ℕ := fun α => (q₀ : ℕ) ^ n' α with hPos22
  haveI hQuotNeZero4 : ∀ α, NeZero (commonModulus / targetModulus α) := fun α => ⟨(Nat.div_pos (by rw [hBasePos3 α, hModulusEq]; exact Nat.pow_le_pow_right q₀.2.pos (hk α))
    (NeZero.pos _)).ne'⟩
  set ν : ArithmeticModel.LocalPointData w.A := restrictedLocalPointData Ps (fun P => coneSum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • partitionValue w.A.toEquivariantModel
        (fun ω => (((paddedTensor k ω).val : ZMod (P : ℕ)), (paddedTensor k ω).val / Ω k.1, (0 : Fin 1)))) with hν
  have hTPos : (0 : ℝ) < sc.T := by linarith only [sc.hundred_le_T]
  have hTwentyOffLe : 20 * auxiliaryOffset + 1 ≤ c := by omega
  have hTwentyOffLeCN : 20 * auxiliaryOffset ≤ c * (sc.n + 1) :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by positivity))
  have hTPrimePowLe : sc'.T ^ auxiliaryOffset ≤ (g.β * sc.T) ^ (c) := by
    rw [h'T, ← pow_mul]
    exact le_trans (pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) _)
      (pow_le_pow_right₀ hOneLeBetaMulT (by omega))
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith only [sc.seven_le_Y]
  have hOneLeQZero : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have hσ' : (Fintype.card σ : ℝ) ≤ sc'.T := le_trans hσ hTT'
  have hfB : ∀ α i, ((hConstants2 α).towerRect (iA α)).f i ≤ sc'.n := by
    intro α i
    rw [hPrimeN]
    simp only [TowerConstants2.towerRect, TowerConstants2.tensorPowBinomTerm]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((hConstants2 α).anti (Nat.zero_le i)) (hTilesNLe α))
    · exact Nat.zero_le _
  have hBetaExpProp2 : ∀ α, ((hConstants2 α).towerRect (iA α)).ImportedBelow (g.β * Real.exp (iA α * g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstants2.towerRect] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (iA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) g.eta_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_pos.le
    · exact absurd rfl hf
  have hModLower : ∀ _ : σ, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ auxiliaryOffset ≤ commonModulus := by
    intro _
    rw [h'Y, hPrimeN, h'T]
    have hb20 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
    have : (g.β * sc.T ^ 20) ^ auxiliaryOffset ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) :=
      le_trans (pow_le_pow_left₀ (mul_pos g.beta_pos (by positivity)).le hb20 auxiliaryOffset)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeBetaMulT hTwentyOffLeCN)
    exact le_trans (mul_le_mul_of_nonneg_left this (pow_nonneg hYNonneg _)) auxTerm
  have hLogModLe : ∀ _ : σ, Real.log commonModulus ≤ z := by
    intro _; rw [hModulusEq]; push_cast; rw [Real.log_pow]; exact hLogLe32
  have hzNonneg : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeQZero)) hLogLe32
  have hzLeT2 : z ≤ sc'.T := le_trans hzLeT hTT'
  have hRLeG : R ≤ sc'.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := hRPow
      _ ≤ g.β * sc'.T := le_mul_of_one_le_right g.beta_pos.le hOneLeTPrime
      _ ≤ (g.β * sc'.T) ^ (auxiliaryOffset + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTPrime) (by omega)
      _ ≤ sc'.G := hPrimeUpper
  have hBoundLeG : gapBound ≤ sc'.G := le_trans hGapLe3 hGG'
  have hOneLeOmega : ∀ α, 1 ≤ Ω α := fun α => Nat.one_le_pow _ _ q₀.2.pos
  have hOmegaCast : ∀ α, (Ω α : ℝ) = (q₀ : ℝ) ^ n' α := fun α => by simp [hPos22]
  have hTPowLeOmega3 : ∀ α, sc'.T ^ auxiliaryOffset ≤ Ω α := fun α => by
    rw [hOmegaCast α]
    exact le_trans hTPrimePowLe (le_trans (le_mul_of_one_le_left (by positivity) hOneLeY) (hYBound28 α))
  have hOmegaTPowLe2 : ∀ α, (Ω α : ℝ) * sc'.T ^ auxiliaryOffset ≤ commonModulus := fun α => by
    rw [hOmegaCast α, hModulusEq]; push_cast
    calc (q₀ : ℝ) ^ n' α * sc'.T ^ auxiliaryOffset ≤ (q₀ : ℝ) ^ n' α * (q₀ : ℝ) ^ b :=
          mul_le_mul_of_nonneg_left (le_trans hTPrimePowLe hb) (by positivity)
      _ = (q₀ : ℝ) ^ (n' α + b) := by rw [pow_add]
      _ ≤ (q₀ : ℝ) ^ k := pow_le_pow_right₀ hOneLeQZero (hk α)
  have hPsLeT : ∀ P ∈ Ps, (P : ℝ) ≤ sc'.T := fun P hP => le_trans (hPs P hP) hTT'
  have hs' : ∀ α P, s α P = 0 ∨ g.β / sc'.T ≤ s α P ∧ s α P ≤ g.β * sc'.T := by
    intro α P
    rcases hs α P with h | ⟨h1, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨le_trans (div_le_div_of_nonneg_left g.beta_pos.le hTPos hTT') h1,
        le_trans h2 (mul_le_mul_of_nonneg_left hTT' g.beta_pos.le)⟩
  have hTPowLeN : sc'.T ^ auxiliaryOffset ≤ N := Nat.le_ceil _
  have hNLeBeta : (N : ℝ) ≤ g.β := by
    have h1 : (N : ℝ) < sc'.T ^ auxiliaryOffset + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ sc'.T ^ auxiliaryOffset := one_le_pow₀ hOneLeTPrime
    have h3 : sc'.T ^ auxiliaryOffset * sc.T ≤ sc.T ^ (c) := by
      rw [h'T, ← pow_mul, ← pow_succ]; exact pow_le_pow_right₀ hOneLeT2 (by omega)
    have h4 : 2 * sc'.T ^ auxiliaryOffset ≤ sc'.T ^ auxiliaryOffset * sc.T := by nlinarith only [h2, sc.hundred_le_T]
    linarith only [h1, h2, h3, h4, hBalance.2.2.2.1]
  have hLogOneLe : ∀ _ : σ, Real.log ((1 : ℕ) : ℝ) ≤ z := fun _ => by simp [hzNonneg]
  have hNondegPair : Uniform2 fun ω (k : σ × Fin N) => (paddedTensor k ω, (0 : Fin 1)) := by
    have := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hNondeg (Equiv.piCongrRight fun _ : σ × Fin N => (Equiv.prodUnique (ZMod commonModulus) (Fin 1)).symm)
    exact this
  have hTOneEqTPrime : scOne.T = sc'.T := by rw [hOneT, h'T, hT]
  have hfA : ∀ α i, (g.intervalRect (iA α) (tA α)).f i ≤ scOne.n := by
    intro α i; rw [hOneN, h1]; simp only [ExtendedGridPoint.intervalRect]; split_ifs <;> omega
  have hBetaExpProp : ∀ α, (g.intervalRect (iA α) (tA α)).ImportedBelow (g.β * Real.exp (tA α * g.η)) := by
    intro α i _ _ hf
    simp only [ExtendedGridPoint.intervalRect] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * g.η ≤ (tA α : ℝ) * g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) g.eta_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) g.beta_pos.le
    · exact absurd rfl hf
  have hConstLower2 : ∀ α, scOne.Y ^ scOne.n * (g.β * scOne.T) ^ auxiliaryOffset ≤ targetModulus α := by
    intro α
    rw [hOneY, hOneN, h1, hY, pow_one, hTOneEqTPrime, hConstEq α]
    have hb20 : (g.β * sc'.T) ^ auxiliaryOffset ≤ (g.β * sc.T) ^ (c) := by
      rw [h'T]
      have : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
      exact le_trans (pow_le_pow_left₀ (mul_pos g.beta_pos (by positivity)).le this auxiliaryOffset)
        (by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeBetaMulT (by omega))
    have hYLeQPow : sc.Y ≤ (q₀ : ℝ) ^ n' α :=
      le_trans (le_mul_of_one_le_right hYNonneg (one_le_pow₀ hOneLeBetaMulT)) (hYBound28 α)
    exact mul_le_mul hYLeQPow (le_trans hb20 hb) (by positivity) (by positivity)
  have hLogConstLe : ∀ α, Real.log (targetModulus α) ≤ z := by
    intro α
    rw [hBasePos3 α]; push_cast; rw [Real.log_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk α) (Real.log_nonneg hOneLeQZero)) hLogLe32
  have hRLeGOne : R ≤ scOne.G :=
    calc R ≤ R ^ (c) := le_self_pow₀ hR1 (by omega)
      _ ≤ g.β := hRPow
      _ ≤ g.β * scOne.T := le_mul_of_one_le_right g.beta_pos.le hOneLeTOne
      _ ≤ (g.β * scOne.T) ^ (auxiliaryOffset + 1) := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTOne) (by omega)
      _ ≤ scOne.G := hOneUpper
  have hBoundLeGOne : baseBound9 ≤ scOne.G := le_trans (hG ▸ hDA) hGLeGOne
  have hOmegaTPowLe : ∀ α, (Ω α : ℝ) * scOne.T ^ auxiliaryOffset ≤ targetModulus α := fun α => by
    rw [hOmegaCast α, hConstEq α, hTOneEqTPrime]
    exact mul_le_mul_of_nonneg_left (le_trans hTPrimePowLe hb) (by positivity)
  have hdvd : ∀ α, targetModulus α ∣ commonModulus := fun α => by rw [hBasePos3 α, hModulusEq]; exact pow_dvd_pow _ (hk α)
  have hmul : ∀ α, targetModulus α * (commonModulus / targetModulus α) = commonModulus := fun α => Nat.mul_div_cancel' (hdvd α)
  have hLogQuotLe : ∀ α, Real.log ((commonModulus / targetModulus α : ℕ) : ℝ) ≤ z := fun α => by
    have h0 : (0 : ℝ) < ((commonModulus / targetModulus α : ℕ) : ℝ) := by exact_mod_cast NeZero.pos _
    refine le_trans (Real.log_le_log h0 (by exact_mod_cast Nat.div_le_self _ _)) (hLogModLe α)
  have hNondegSplit : Uniform2 fun ω (k : σ × Fin N) => (residueLow (targetModulus k.1) (paddedTensor k) ω, quotientDigit (targetModulus k.1) (commonModulus / targetModulus k.1) (paddedTensor k) ω) :=
    nondegenerate_split2 (fun k => targetModulus k.1) (fun k => commonModulus / targetModulus k.1) (fun k => hmul k.1) paddedTensor hNondeg
  have hOmegaDvd : ∀ α, Ω α ∣ targetModulus α := fun α => by rw [hBasePos3 α]; exact pow_dvd_pow _ (Nat.le_add_right _ _)
  obtain ⟨sPrime, hSPrimeAux, hSPrimeBound, hSPrimeSpec⟩ := hConstraint w sc' g (ScalingGridBounds.mono (by omega) hPrimeFinal) σ hσ'
    (fun α => (hConstants2 α).towerRect (iA α)) hfB (fun α => g.β * Real.exp (iA α * g.η)) hBetaExpProp2
    (fun _ => commonModulus) z hModLower hLogModLe hzLeT2 chosenB3 R gapBound ε (CombinedApproxBound.congr_of_Y_eq w hChosenSpec2 hReg2) hR1 hRLeG
    hBoundLeG hε0 hkAux4 Ω hOneLeOmega hTPowLeOmega3 (fun α => hOmegaTPowLe2 α) Ps hPsLeT s radius7 hs' hSLeSupWeight hSupWeightNonneg2 N
    hTPowLeN hNLeBeta (fun _ => 1) hLogOneLe paddedTensor (fun _ _ => (0 : Fin 1)) hNondegPair ν rfl
    (fun P hP => restricted_local_point_data_apply_of_mem _ hP)
  obtain ⟨sOne, hSOneAux, hSOneBound, hSOneSpec⟩ := hConstraint w scOne g (ScalingGridBounds.mono (by omega) hOneFinal) σ (hTOneEqTPrime ▸ hσ')
    (fun α => g.intervalRect (iA α) (tA α)) hfA (fun α => g.β * Real.exp (tA α * g.η)) hBetaExpProp
    targetModulus z hConstLower2 hLogConstLe (hTOneEqTPrime ▸ hzLeT2) chosenA3 R baseBound9 ε (CombinedApproxBound.congr_of_Y_eq w hAControlAux hA3) hR1 hRLeGOne
    hBoundLeGOne hε0 hkAux4 Ω hOneLeOmega (hTOneEqTPrime ▸ hTPowLeOmega3) hOmegaTPowLe Ps (hTOneEqTPrime ▸ hPsLeT) s radius7 (hTOneEqTPrime ▸ hs') hSLeSupWeight hSupWeightNonneg2 N
    (hTOneEqTPrime ▸ hTPowLeN) hNLeBeta (fun α => commonModulus / targetModulus α) hLogQuotLe
    (fun k => residueLow (targetModulus k.1) (paddedTensor k)) (fun k => quotientDigit (targetModulus k.1) (commonModulus / targetModulus k.1) (paddedTensor k)) hNondegSplit ν rfl
    (fun P hP => by
      rw [restricted_local_point_data_apply_of_mem _ hP]
      congr 2
      funext copyIndex2
      congr 1
      exact (partition_split_eq_trivial _ _ (hmul copyIndex2.1) (hOmegaDvd copyIndex2.1) (Nat.pos_of_ne_zero (by have := hOneLeOmega copyIndex2.1; omega)) (paddedTensor copyIndex2)).symm)
  have hPowMono : (g.β * sc.T) ^ cN ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaMulT hcNLe
  have hPowTransfer : ∀ b' : ℕ, (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ b' → sc.T ^ cN ≤ (q₀ : ℝ) ^ b' := fun b' h =>
    le_trans (pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) cN) (le_trans hPowMono h)
  replace hPowTransfer := hPowTransfer b hb
  have hYPowLe : ∀ α, sc.Y * (g.β * sc.T) ^ cN ≤ (q₀ : ℝ) ^ n' α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left hPowMono hYNonneg) (hYBound28 α)
  have hModLowerN : sc.Y ^ sc.n * (g.β * sc.T) ^ (cN * (sc.n + 1)) ≤ commonModulus :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaMulT (Nat.mul_le_mul_right _ hcNLe)) (pow_nonneg hYNonneg _))
      auxTerm
  have hNameApplied := fun α => hName w sc sc₁ g h1 hω hT he hτ hG hlo hY (ScalingGridBounds.mono hcNLe2 hBalance) q₀ hq₀ L (hConstants2 α) (iA α)
    (tA α) hK hLEtaBound (hiAux α).1 (hiAux α).2.1 (hiAux α).2.2 (hBaseChange α) (hTilesAux α) (hTilesNLe α) (n' α) b k z (hn' α) (hk α)
    hPowTransfer (hYPowLe α) hLogLe32 hzLeT (targetModulus α) commonModulus (hBasePos3 α) hModulusEq hModLowerN (weightsA α) (JB α)
  choose S hS using hNameApplied
  set r : ℝ≥0 := (⌈sc.T ^ 3⌉₊ : ℝ≥0) with hr
  set fracPart : w.A.M.F := partitionValue w.A.toEquivariantModel (fun ω (k : σ × Fin N) => (paddedTensor k ω).val / Ω k.1) with hPartition4
  set yh : w.A.M.F := coneSum Finset.univ (fun k : σ × Fin N => S k.1 (paddedTensor k)) ⊞₂ (2 * r) • fracPart with hyh
  have hDistBound : dist ((w.combinedApproximant (fun k : σ × Fin N => chosenA3 k.1) (fun k => residueLow (targetModulus k.1) (paddedTensor k)) ⊞₂ r • fracPart) ⊞₂
      (w.combinedApproximant (fun k : σ × Fin N => chosenB3 k.1) paddedTensor ⊞₂ r • fracPart)) yh ≤
      (sc.T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) := by
    have key := partition_quotient_approx_bound w targetModulus hdvd Ω (fun α => (weightsA α).Y) (fun α => (JB α).Y) S
      (fun α X hX => ⟨(weightsA α).fix X hX, (weightsA α).mean X hX⟩) (fun α X hX => ⟨(JB α).fix X hX, (JB α).mean X hX⟩)
      (fun α X hX => ⟨(hS α).1.perm_apply_eq_of_fixes_torsion hX, (hS α).2.1 X hX⟩) r (ρ := (sc.T ^ 3)⁻¹)
      (fun α X hX => (hS α).2.2.2.2.2.2 X hX) paddedTensor hNondeg
    simp only [Setup2.combinedApproximant, hAControlAux, hChosenSpec2]
    exact key
  rw [hTOneEqTPrime] at hSOneAux hSOneBound hSOneSpec
  set δ : ℝ := (sc'.T)⁻¹ with hδ
  set R₁ : ℝ := ((N : ℝ) * R * sc'.T) ^ (auxiliaryOffset + 2) with hR₁
  set B₁ : ℝ := r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2)) with hB₁
  have hOneLeNRT : (1 : ℝ) ≤ N * R * sc'.T :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hOneLeTPrime) hTPowLeN) hR1) hOneLeTPrime
  have hPowLeROne : ((N : ℝ) * R * sc'.T) ^ auxiliaryOffset ≤ R₁ := pow_le_pow_right₀ hOneLeNRT (by omega)
  have hOneLeROne : 1 ≤ R₁ := one_le_pow₀ hOneLeNRT
  have hDeltaPos : 0 < δ := inv_pos.mpr (by linarith)
  have hδ1 : δ ≤ 1 := inv_le_one_of_one_le₀ hOneLeTPrime
  have hLocFrac : Loc (fun ω (k : σ × Fin N) => (paddedTensor k ω).val / Ω k.1) :=
    hNondeg.1.comp (fun v (k : σ × Fin N) => (v k).val / Ω k.1)
  have hMeanZero : fracPart.mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hLocFrac)).1
  have hSmulMeanZero : (r • fracPart).mean2 = 0 := by rw [Filtration2.degree_smul, hMeanZero, mul_zero]
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneLeTPrime) hTPowLeN
  have hK1 : (1 : ℝ) ≤ Fintype.card σ * N :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast Fintype.card_pos) hN1
  have hCardNLe : (Fintype.card σ : ℝ) * N ≤ sc.T * N := mul_le_mul_of_nonneg_right hσ (Nat.cast_nonneg _)
  have hTensorSpec := ZeroEstimates.EntropyNormBounds.entropy_blocks_le paddedTensor hNondeg Ω (hLogModLe hSigmaNonempty.some)
  have hrR : (r : ℝ) = (⌈sc.T ^ 3⌉₊ : ℝ) := by rw [hr, NNReal.coe_natCast]
  have hr1 : (1 : ℝ) ≤ r := by
    rw [hrR]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos hTPos 3)).ne'
  have hrLe : (r : ℝ) ≤ 2 * sc.T ^ 3 := by
    rw [hrR]
    linarith only [Nat.ceil_lt_add_one (pow_pos hTPos 3).le, one_le_pow₀ (n := 3) hOneLeT2]
  have hΦ : w.PathApproximation (r • fracPart) R₁ B₁ δ :=
    ZeroEstimates.EntropyNormBounds.pathApprox_scaled_partition w hLocFrac r hTensorSpec hK1 hCardNLe hzNonneg hzLeT sc.hundred_le_T hN1 hR1 h'T hδ hr1 hrLe (by omega)
  have hNondegEach : ∀ k : σ × Fin N, Uniform2 (paddedTensor k) := fun k => (nondegenerate_family_iff.mp hNondeg).1 k
  have hYhMeanZero : yh.mean2 = 0 :=
    ZeroEstimates.EntropyNormBounds.firstMoment_boxSum_add _ _ _ (fun k => (hS k.1).2.1 (paddedTensor k) (hNondegEach k)) hMeanZero
  have h0 := adjusted_height_pair_sum_nonneg w ν (hSOneAux.mono hPowLeROne le_rfl) (hSPrimeAux.mono hPowLeROne le_rfl) hOneLeROne hSOneSpec hSPrimeSpec
    hSOneBound hSPrimeBound hSmulMeanZero hΦ hDistBound hYhMeanZero hDeltaPos hδ1
  have hs0 : ∀ α P, 0 ≤ s α P := fun α P => by
    rcases hs α P with h | ⟨h1, -⟩
    · exact h.ge
    · exact le_trans (div_nonneg g.beta_pos.le hTPos.le) h1
  have hFortyOneLeC : 41 ≤ c := by
    have h3 : 3 ≤ auxiliaryOffset + 3 := by omega
    have : 1800 ≤ c₀ := by
      rw [hc₀]
      calc 1800 = 200 * 3 * 3 := by norm_num
        _ ≤ 200 * (auxiliaryOffset + 3) * (auxiliaryOffset + 3) := Nat.mul_le_mul (Nat.mul_le_mul_left 200 h3) h3
    omega
  have hTPowLeOmega : ∀ α, sc.T ^ 41 ≤ (Ω α : ℝ) := fun α => by
    rw [hOmegaCast α]
    calc sc.T ^ 41 ≤ (g.β * sc.T) ^ 41 := pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) 41
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaMulT hFortyOneLeC
      _ ≤ sc.Y * (g.β * sc.T) ^ c := le_mul_of_one_le_left (by positivity) hOneLeY
      _ ≤ _ := hYBound28 α
  obtain ⟨hprime, hsize⟩ := EntropyNormBounds.padded_partition_entropy_sum_le w Ω (fun α => dvd_trans (hOmegaDvd α) (hdvd α)) hOneLeOmega
    sc.hundred_le_T hTPowLeOmega Ps hPs (hLogModLe hSigmaNonempty.some) hzLeT paddedTensor hNondeg S (fun α => (hS α).1) (fun α => (hS α).2.1)
    (fun α => (hS α).2.2.1) (fun α => (hS α).2.2.2.1) (fun α => (hS α).2.2.2.2.1)
    (fun α => (hS α).2.2.2.2.2.1) s radius7 hs0 hSLeSupWeight hSupWeightNonneg2
  have hNormBound : norm2 yh.center2 ≤ 10 * sc.T ^ 4 * (Fintype.card σ * N) :=
    ZeroEstimates.EntropyNormBounds.norm_centered_le (fun k : σ × Fin N => S k.1 (paddedTensor k)) fracPart r (fun k => (hS k.1).2.2.1 (paddedTensor k) (hNondegEach k))
      (by rw [hPartition4, normFromZero_partitionElement_sq hLocFrac]; exact hTensorSpec) (by simp [Fintype.card_prod]) hK1 hzNonneg hzLeT sc.hundred_le_T hrLe hYhMeanZero
  haveI := hSigmaNonempty
  exact EntropyNormBounds.prime_log_weighted_sum_le sc.hundred_le_T h'T hTPowLeN (Nat.ceil_lt_add_one (by positivity)).le hR1 hRPow hBalance.2.2.2.1
    (hc₀ ▸ hcZeroLe) hOneLeBeta (log_beta_le_T hc1 hBalance) rfl hTOneEqTPrime hσ hzNonneg hzLeT hε0 hr1 hrLe hPs hSupWeightNonneg2 h0 hprime
    hNormBound (EntropyNormBounds.entropy_error_terms_le sc.hundred_le_T) (EntropyNormBounds.sum_log_primes_le3 hOneLeT2 hPs) hsize

end ZeroEstimates
