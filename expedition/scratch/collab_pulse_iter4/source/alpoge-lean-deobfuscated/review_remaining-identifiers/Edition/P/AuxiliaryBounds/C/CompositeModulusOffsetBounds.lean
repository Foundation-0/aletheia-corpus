/- Reading edition
Provides an offset threshold for composite modulus data, and bounds slot weighted profile
integrals for primes in the second set from below and by zero.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeDataPart2
public import P.AuxiliaryBounds.P.PrimeComponentConstruction
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.G.GeometricLayerSums
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace CompositeModulusData

open Classical in
theorem exists_aux_offset (hC : CombinedHeightEstimate L) :
    ∃ exponent18 : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), exponent18 ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus, Uniform2 (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ exponent18
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ exponent18
    ∃ witnessOne witnessPrime : w.W.M.F,
      w.IsRat witnessOne R₁ (D.N * D.heightA + R₁) ∧
      dist witnessOne (w.combinedApproximant (fun i : κ × Fin D.N => D.weightsA i.1) (fun i o => reduceCoords (targetModulus i.1) (X i o))) ≤
        4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.adjustedD (D.ν X) witnessOne ≤ D.N * (D.heightA - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
        ((D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat witnessPrime R₁ (D.N * D.heightB + R₁) ∧
      dist witnessPrime (w.combinedApproximant (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.supportedSet * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.adjustedD (D.ν X) witnessPrime ≤ D.N * (D.heightB - ∑ p ∈ D.Ps ∪ D.P₂, w.logPrimeWeight p * ∑ α,
        (((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.supportedSet * D.ε * D.primeWeight3 p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ D hDCond hc X hX R₁ m₁
  obtain ⟨hOmega, hn', hLo, hY', hT', hτ', hOneLeBetaTau, -, -, hEBound, hG', hBetaTPowLeG, hBalance⟩ := D.inner'
  have hHundredLeT : (100 : ℝ) ≤ D.sc.T := D.sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ D.sc.T := by linarith only [hHundredLeT]
  have hTPos23 : (0 : ℝ) < D.sc.T := by linarith only [hHundredLeT]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ hOneLeT2 (by norm_num)
  have hOneLeTPrime : (1 : ℝ) ≤ D.sc'.T := le_trans hOneLeT2 hTT'
  have hTPrimePos : (0 : ℝ) < D.sc'.T := by linarith only [hOneLeTPrime]
  have hTPowLeBeta : D.sc.T ^ c ≤ D.g.β := D.compat13.1.2.2.2.1
  have hOneLeBeta : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ hOneLeT2) hTPowLeBeta
  have hBetaPos : (0 : ℝ) < D.g.β := by linarith only [hOneLeBeta]
  have hOneLeBetaT : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT2
  have hc1 : 1 ≤ c₁ := by omega
  have hOneLeY : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.seven_le_Y]
  have hYNonneg : (0 : ℝ) ≤ D.sc.Y := by linarith only [hOneLeY]
  have hGNonneg : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.threshold_le_half, hHundredLeT]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.tPowInvPos.le (one_le_pow₀ hOneLeTPrime)) hEBound
  have hGLeGPrime : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left hGNonneg (one_le_pow₀ hOneLeTPrime)) hG'
  have hCardDLeBoxBound : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  have hHundredLeBoxSize : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hCardDLeT : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have hPowerLowerBound : w.supportedSet ^ 10 ≤ D.sc.T := D.compat13.2.2.2
    have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ (by linarith only [hHundredLeBoxSize]) (by norm_num)
    linarith only [hCardDLeBoxBound, this, hPowerLowerBound]
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_index
  have hNZeroNeZero : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have hMZeroNeZero : w.m0 ≠ 0 := w.reduction8.hMZeroPos3.ne'
  have hOneLeVOne : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ hOneLeT2) D.hTPowLeVOne
  have hVOneNeZero : D.v₁ ≠ 0 := by
    intro h; rw [h] at hOneLeVOne; norm_num at hOneLeVOne
  have hModuliFactorization : ∀ α, targetModulus α = w.m0 * D.N₀ * D.u α * D.v₁ := D.hModulusProduct
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (targetModulus α) (by rw [hModuliFactorization α, h]; ring)
  have hVPrimeNeZero2 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne commonModulus (by rw [D.hQFactorization α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨hMZeroNeZero⟩
  haveI : NeZero D.v₁ := ⟨hVOneNeZero⟩
  haveI hMNeZero2 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero hNZeroNeZero (hu0 α)⟩
  haveI hVPrimeNeZero : ∀ α, NeZero (D.v' α) := fun α => ⟨hVPrimeNeZero2 α⟩
  have hModuliEqOmegaMulVOne : ∀ α, targetModulus α = D.Ω α * D.v₁ := fun α => by
    rw [hModuliFactorization α]; simp only [CompositeModulusData.Ω, CompositeModulusData.M]; ring
  have hOneLeOmega : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero hMZeroNeZero (mul_ne_zero hNZeroNeZero (hu0 α)))
  have hNZeroLeModuli : ∀ α, (D.N₀ : ℝ) ≤ targetModulus α := fun α => by
    have : D.N₀ ≤ targetModulus α := by
      rw [hModuliFactorization α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hMZeroNeZero)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hVOneNeZero)
    exact_mod_cast this
  have hModuliLeModulus : ∀ α, (targetModulus α : ℝ) ≤ commonModulus := fun α => by
    have : targetModulus α ≤ commonModulus := by rw [D.hQFactorization α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hVPrimeNeZero2 α))
    exact_mod_cast this
  have hYPowMulBetaTPowLeNZero : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT ?_) (pow_nonneg hYNonneg _)) D.hNZeroLower
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hYLeYPow : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ hOneLeY (by have := D.sc.one_le_n; omega)
  have hBetaTPrimePowLeBetaTPow : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeBetaT (by omega))
  have hTPrimePowLeTPow : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ hOneLeT2 (by omega)
  have hPowerLowerBound : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left hTPos23.le hOneLeBeta
      have h6 : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, hHundredLeT]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact h6
    linarith only [h2, h3]
  have hCardYPowLeTauPrimeMul : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have hCardYPowBetaLeX : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans hYPowMulBetaTPowLeNZero hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left hPowerLowerBound (pow_nonneg hYNonneg D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul hOneLeBetaTau hCardYPowBetaLeX (by positivity) (le_trans (by positivity) hOneLeBetaTau)
  have hA' : ∀ α, ∃ J' : w.VanishingWeights D.scaleAPrime 1 (targetModulus α) (D.g.intervalRect (D.iA α) (D.tA α)).toBoundedStep, J'.Y = (D.weightsA α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := Setup2.VanishingWeights.of_le_params w (D.weightsA α) (sc' := D.scaleAPrime)
      (D.ω₁'.trans (hOmega.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.hLoPrimeEq2.trans (hLo.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.scOne_G_eq]; exact hGLeGPrime) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := hCardYPowLeTauPrimeMul (targetModulus α) (hNZeroLeModuli α)
        have hCardYLeCardYPow : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, hCardYLeCardYPow])
    obtain ⟨J₂, hJTwoEq⟩ := Setup2.VanishingWeights.exists_of_weights_eq w J₁ (D.g.intervalRect_toBoundedStep (D.tiles α).2.2).symm
    exact ⟨J₂, hJTwoEq.trans hJ₁⟩
  choose chosenA hAControlAux using hA'
  have hB' : ∀ α, ∃ J' : w.VanishingWeights D.sc' D.σ commonModulus ((D.hConstants2 α).towerRect (D.iA α)).toBoundedStep, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := Setup2.VanishingWeights.of_le_params w (D.JB α) (sc' := D.sc') hOmega hn' hLo hY' hTT' hee hGLeGPrime hτ'
      (by rw [hY', hn']; exact hCardYPowLeTauPrimeMul commonModulus (le_trans (hNZeroLeModuli α) (hModuliLeModulus α)))
    obtain ⟨J₂, hJTwoEq⟩ := Setup2.VanishingWeights.exists_of_weights_eq w J₁
      ((D.hConstants2 α).towerRect_toBoundedStep (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, hJTwoEq.trans hJ₁⟩
  choose chosenB hBSpec15 using hB'
  have hBalanceOne : w.HasBalancedWitness c0 D.scaleAPrime D.g :=
    Setup2.HasBalancedWitness.mono w (by omega) (Setup2.HasBalancedWitness.congr_of_fields_eq w hBalance D.ω₁' D.T₁' D.e₁' D.τ₁' D.hLoPrimeEq2 D.Y₁')
  have hBalancePrime : w.HasBalancedWitness c0 D.sc' D.g := Setup2.HasBalancedWitness.mono w (by omega) hBalance
  have hRLeGPrime : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.one_le_radius2 (by omega)
      _ ≤ D.g.β := D.hRPowLeBeta
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right hBetaPos.le hOneLeTPrime
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTPrime) (by omega)
      _ ≤ D.sc'.G := hBetaTPowLeG
  have hZLeTPrime : D.z ≤ D.sc'.T := le_trans D.hZLeT5 hTT'
  have hOneLeModulus : (1 : ℝ) ≤ commonModulus := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne commonModulus)
  have hZNonneg : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hOneLeModulus)) D.hCardMulLogQLeZ
  have hCardKappaLeTPrime : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have hOmegaTPrimePowLeModuli : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ targetModulus α := fun α => by
    rw [hModuliEqOmegaMulVOne α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans hTPrimePowLeTPow D.hTPowLeVOne) (Nat.cast_nonneg _)
  have hOmegaTPrimePowLeModulus : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ commonModulus := fun α => le_trans (hOmegaTPrimePowLeModuli α) (hModuliLeModulus α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.card_slotIndex.ne') (le_trans (D.hPsSpec p hp).2.2.1 hTT')
    · exact le_trans ((D.hQsSpec _ ((mem_pairsOver D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.exists_small_prime_divisors hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.hCouplingError p ≠ ⊥ ∧ D.hCouplingError p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.hCouplingError p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, h6, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTPrime (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hCases14 : ∀ α p, D.hComm4 α p = 0 ∨ D.g.β / D.sc'.T ≤ D.hComm4 α p ∧ D.hComm4 α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have hBetaDivTPrimeLeBetaDivT : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left hBetaPos.le hTPos23 hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' hBetaPos.le
    unfold CompositeModulusData.hComm4
    split_ifs
    · rcases D.hWeightRange α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans hBetaDivTPrimeLeBetaDivT h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans hBetaDivTPrimeLeBetaDivT D.hATwoLower, le_trans D.hATwoUpper hmul⟩
    · exact Or.inl rfl
  have hPointwiseBound : ∀ α p, D.hComm4 α p ≤ D.primeWeight3 p := by
    intro α p
    unfold CompositeModulusData.hComm4 CompositeModulusData.primeWeight3
    split_ifs
    · exact D.hLeSupWeight α p
    · exact le_rfl
    · exact le_rfl
  have hUpperBoundNonneg : ∀ p, 0 ≤ D.primeWeight3 p := by
    intro p
    unfold CompositeModulusData.primeWeight3
    split_ifs
    · exact D.hSupWeightNonneg p
    · exact le_trans (div_nonneg hBetaPos.le hTPos23.le) D.hATwoLower
    · exact le_rfl
  have hTPrimePowLeN : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ hOneLeTPrime (by omega)) D.pow_le_count
  have hNLeBeta : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ hOneLeT2
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ hOneLeT2 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, hHundredLeT]
    linarith only [D.count_le_pow_add_one, h1, hTPowLeBeta]
  have hLogCardResidueMapsLeZ : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.hCardMulLogQLeZ
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hVPrimeNeZero2 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ commonModulus :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (targetModulus α))) (D.hQFactorization α).symm.le
    exact_mod_cast this
  have hLogCardUnitLeZ : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [hZNonneg]
  have hCardLogModuliLeZ : ∀ α, (Fintype.card w.D : ℝ) * Real.log (targetModulus α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (targetModulus α)) (hModuliLeModulus α))
      (Nat.cast_nonneg _)) D.hCardMulLogQLeZ
  have hCardLogModulusLeZ : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log commonModulus ≤ D.z := fun _ => D.hCardMulLogQLeZ
  have hScaleOneProductLeModuli : ∀ α, D.scaleAPrime.Y ^ D.scaleAPrime.n * (D.g.β * D.scaleAPrime.T) ^ c0 ≤ targetModulus α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul hYLeYPow hBetaTPrimePowLeBetaTPow (by positivity) (pow_nonneg hYNonneg _)) (le_trans hYPowMulBetaTPowLeNZero (hNZeroLeModuli α))
  have hScalePrimeProductLeModulus : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ commonModulus := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left hBetaTPrimePowLeBetaTPow (pow_nonneg hYNonneg _))
      (le_trans hYPowMulBetaTPowLeNZero (le_trans (hNZeroLeModuli α) (hModuliLeModulus α)))
  have hfA : ∀ α i, (D.g.intervalRect (D.iA α) (D.tA α)).f i ≤ D.scaleAPrime.n := by
    intro α i; rw [D.n₁']; simp only [ExtendedGridPoint.intervalRect]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.hConstants2 α).towerRect (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [TowerConstants2.towerRect, TowerConstants2.tensorPowBinomTerm]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.hConstants2 α).anti (Nat.zero_le i)) (D.hTilesNLe2 α))
    · exact Nat.zero_le _
  have hImportedBelowTauFix : ∀ α, (D.g.intervalRect (D.iA α) (D.tA α)).ImportedBelow (D.g.β * Real.exp (D.tA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [ExtendedGridPoint.intervalRect] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.tA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.eta_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) hBetaPos.le
    · exact absurd rfl hf
  have hImportedBelowIA : ∀ α, ((D.hConstants2 α).towerRect (D.iA α)).ImportedBelow (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [TowerConstants2.towerRect] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.eta_pos.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) hBetaPos.le
    · exact absurd rfl hf
  have hResiduePairNondeg : Uniform2 fun o (k : κ × Fin D.N) =>
      ((fun k o => reduceCoords (targetModulus k.1) (X k o)) k o, (fun k o => highResidues (targetModulus k.1) (D.v' k.1) (X k o)) k o) :=
    nondegenerate_pi_low_high_split (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (targetModulus := fun k : κ × Fin D.N => targetModulus k.1)
      (fun k => by rw [hModuliFactorization k.1]; simp only [CompositeModulusData.M]; ring) (fun k => D.hQFactorization k.1) hX
  have hXUnitPairNondeg : Uniform2 fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : SampleDomain) => ()) k o) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (ResidueVector w.D commonModulus)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := localPointOfFamily_supp _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun k : κ × Fin D.N =>
      (D.hComm4 k.1 p).toNNReal • partitionValue w.W (fun o => (Ideal.Quotient.mk (D.hCouplingError p)
        (w.galoisIntegerLift 1 (fun o => reduceCoords (targetModulus k.1) (X k o)) o), coordinateQuotient2 (D.Ω k.1) (reduceCoords (targetModulus k.1) (X k o)),
          highResidues (targetModulus k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [CompositeModulusData.ν, localPointOfFamily_apply _ hp]
    exact congrArg _ (D.primeComponent_eq_reduced_sum hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.stageFactor p).nu2 (coneSum Finset.univ fun k : κ × Fin D.N =>
      (D.hComm4 k.1 p).toNNReal • partitionValue w.W (fun o => (Ideal.Quotient.mk (D.hCouplingError p) (w.galoisIntegerLift D.σ (X k) o),
        coordinateQuotient2 (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [CompositeModulusData.ν, localPointOfFamily_apply _ hp]
    exact congrArg _ (D.primeComponent_eq_sigma_sum hX hp).symm
  obtain ⟨witnessOne, hWitnessOne, hYAApprox, hResultOne⟩ := hS w D.scaleAPrime D.g hBalanceOne 1 κ (by rw [D.T₁']; exact hCardKappaLeTPrime)
    (fun α => D.g.intervalRect (D.iA α) (D.tA α)) hfA (fun α => D.g.β * Real.exp (D.tA α * D.g.η)) hImportedBelowTauFix
    targetModulus D.z hScaleOneProductLeModuli hCardLogModuliLeZ (by rw [D.T₁']; exact hZLeTPrime) chosenA D.R D.heightA D.ε (CombinedApproxBound.congr_of_Y_eq w hAControlAux D.hAControl)
    D.one_le_radius2 (by rw [D.scOne_G_eq]; exact hRLeGPrime) (by rw [D.scOne_G_eq]; exact le_trans D.hHeightALeG hGLeGPrime) D.hEpsNonneg2 D.eps_le_one
    D.Ω hOneLeOmega (by rw [D.T₁']; exact hOmegaTPrimePowLeModuli) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.hCouplingError
    (by rw [D.T₁']; exact hπ') D.hComm4 D.primeWeight3 (by rw [D.T₁']; exact hCases14) hPointwiseBound hUpperBoundNonneg D.N
    (by rw [D.T₁']; exact hTPrimePowLeN) hNLeBeta (fun α => w.D → ZMod (D.v' α)) hLogCardResidueMapsLeZ
    (fun k o => reduceCoords (targetModulus k.1) (X k o)) (fun k o => highResidues (targetModulus k.1) (D.v' k.1) (X k o)) hResiduePairNondeg (D.ν X) hsupp hnA
  obtain ⟨witnessPrime, hWitnessPrime, hSPrimeBound, hResultPrime⟩ := hS w D.sc' D.g hBalancePrime D.σ κ hCardKappaLeTPrime
    (fun α => (D.hConstants2 α).towerRect (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) hImportedBelowIA
    (fun _ => commonModulus) D.z hScalePrimeProductLeModulus hCardLogModulusLeZ hZLeTPrime chosenB D.R D.heightB D.ε (CombinedApproxBound.congr_of_Y_eq w hBSpec15 D.hBControl2)
    D.one_le_radius2 hRLeGPrime (le_trans D.hHeightBLeG hGLeGPrime) D.hEpsNonneg2 D.eps_le_one
    D.Ω hOneLeOmega hOmegaTPrimePowLeModulus (D.Ps ∪ D.P₂) hPs π D.hCouplingError hπ' D.hComm4 D.primeWeight3 hCases14 hPointwiseBound hUpperBoundNonneg D.N hTPrimePowLeN hNLeBeta
    (fun _ => Unit) hLogCardUnitLeZ X (fun _ _ => ()) hXUnitPairNondeg (D.ν X) hsupp hnB
  have hOneLeNRTPrime : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.hNPos8
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.one_le_radius2) hOneLeTPrime
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ hOneLeNRTPrime (Nat.le_succ _)
  have hOneLeLogBetaGPrime : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have hHundredLeGPrime : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans hHundredLeT hTT') D.sc'.threshold_le_half
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, hHundredLeGPrime, hOneLeBeta]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hOneLeNRTPrime hOneLeLogBetaGPrime) (Nat.le_succ _)
  have hLowResiduesEq : w.combinedApproximant (fun k : κ × Fin D.N => chosenA k.1) (fun k o => reduceCoords (targetModulus k.1) (X k o)) =
      w.combinedApproximant (fun i : κ × Fin D.N => D.weightsA i.1) (fun i o => reduceCoords (targetModulus i.1) (X i o)) := by
    simp only [Setup2.combinedApproximant, hAControlAux]
  have hXEqJB : w.combinedApproximant (fun k : κ × Fin D.N => chosenB k.1) X = w.combinedApproximant (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [Setup2.combinedApproximant, hBSpec15]
  rw [D.T₁'] at hWitnessOne hYAApprox hResultOne
  rw [D.scOne_G_eq] at hResultOne
  rw [hLowResiduesEq] at hYAApprox
  rw [hXEqJB] at hSPrimeBound
  exact ⟨witnessOne, witnessPrime, Ext.IsRat.mono hWitnessOne hR₁ (add_le_add le_rfl hR₁), hYAApprox, le_trans hResultOne (add_le_add le_rfl hm₁),
    Ext.IsRat.mono hWitnessPrime hR₁ (add_le_add le_rfl hR₁), hSPrimeBound, le_trans hResultPrime (add_le_add le_rfl hm₁)⟩

theorem composite_stage_bounds {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
    [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) {p : Place2 L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.tA α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.intervalRect (D.iA α) (D.tA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.tA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.hConstants2 α).towerRect (D.iA α)).cappedRectangleSumAboveCutoff (D.g.β * Real.exp (D.iA α * D.g.η)) (D.hComm4 α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.disjoint_primes h hp
  have hCases14 : D.hComm4 α p = D.a₂ := by simp only [hComm4, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (mem_pairsOver D.Qs p).1 hp
  have hTPos23 : (0 : ℝ) < D.sc.T := by linarith only [D.sc.hundred_le_T]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.beta_pos.le hTPos23.le) D.hATwoLower
  rw [hCases14]
  refine ⟨(rect_aux_bounds D.g (D.tiles α).2.2 ((D.hQsSpec _ hQ).2.2.2 α) (D.hBetaExpLeATwo α)).1, ?_⟩
  unfold RectangleRepresentation.cappedRectangleSumAboveCutoff
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.eta_pos.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.beta_pos.le (Real.exp_pos _).le)) ha)

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
