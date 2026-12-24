/- Reading edition
Under band approximant and perturbation hypotheses, bounds Gram pairings of normalization
realizations against reduced integer lifts by 1/T and shows modulus reductions preserve
nondegeneracy.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusScaleSetup
public import P.AuxiliaryBounds.I.ImportedChainGramBound
public import P.AuxiliaryBounds.T.TowerChainConstruction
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

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusEstimates

namespace Reduction26

theorem normalization_gram_le_inv_T (hH : BandApproximantExists L) (hR : PerturbationDistanceBound L) :
    ∃ cF : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : InfiniteDepthScaling, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.innerScale.T → w.HasBalancedWitness cF s D.g →
    ∀ (J : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep)) (α : κ) (Y : SampleDomain → ResidueVector w.D (D.M α)), Uniform2 Y →
      pairing2 (w.sumVanishingWeights (J α) Y) (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) D.N₀ (w.galoisIntegerLift 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := ZeroEstimates.Field.Quantitative2.exists_uniform_partition_gram_bound hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ D hcF hk hc s hsn hsY hSqrtNonneg12 hSecondBound15 J α Y hY2
  have hOneLeT : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.hundred_le_T
  have hTPos : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.hundred_le_T
  have hStepTEqPow : s.T = D.sc.T ^ k := hSqrtNonneg12.trans D.hInnerScale.2.2.2.2.1
  have hTLeStepT : D.sc.T ≤ s.T := by rw [hStepTEqPow]; exact le_self_pow₀ hOneLeT (by omega)
  have hKMulCfLeC : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, hTPowLeBeta, _⟩, _⟩ := D.compat13
  have hOneLeBeta : 1 ≤ D.g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hOneLeBetaT : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have hOneLeQ : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.hPowerLower5 α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeT)
      (Real.one_le_rpow hOneLeQ (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨hL, hCanMatch, hWeightedDegreeBudget⟩ := D.tiles α
  obtain ⟨C, hC⟩ := exists_imported_chain_of_constant_steps (D.hConstants2 α) D.σ (n := s.n) D.K_le_two_L hL hCanMatch hWeightedDegreeBudget (D.hTilesOneOnInterval α) (D.hTilesZeroAbove α)
    (by rw [hsn]; exact D.hTilesNLe2 α) s.one_le_n
  have hExpLpEtaBound : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.hPrimeEqQZero]
    refine D.hExpLEtaBound.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le hTPos hTLeStepT
    linarith
  have hst : ∀ τ', (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep =
      (C.S ((D.hConstants2 α).n + 1) τ').toBoundedStep := by
    intro τ'
    funext m μ
    unfold RectangleRepresentation.toBoundedStep
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.hPointwiseEq3]
    rfl
  have : NeZero (D.N₀ * D.u α) := instNeZeroModulus2 D α
  let J' : w.VanishingWeightsFamily s (D.N₀ * D.u α) (fun τ' => ((C.mono hExpLpEtaBound).S ((D.hConstants2 α).n + 1) τ').toBoundedStep) :=
    fun τ' => Classical.choose (ZeroEstimates.Field.Quantitative2.Setup2.VanishingWeights.exists_of_weights_eq w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (ZeroEstimates.Field.Quantitative2.Setup2.VanishingWeights.exists_of_weights_eq w (J α τ') (hst τ'))
  have hCoeffEq : w.sumVanishingWeights J' Y = w.sumVanishingWeights (J α) Y := by
    unfold Setup2.sumVanishingWeights
    simp only [hJ']
  rw [← hCoeffEq]
  refine hcf w s D.g hSecondBound15 D.p₀ ?_ ?_ ((D.hConstants2 α).n + 1) 1 D.σ ?_ (C.mono hExpLpEtaBound) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y hY2
  · rw [D.hPrimeEqQZero]; exact D.hqZeroSplit
  · rw [D.hPrimeEqQZero]; exact D.hLogQBound5.trans hTLeStepT
  · have := D.hTilesNLe2 α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.hPrimeEqQZero]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.hQsSpec Q hQ).2.1 (Subtype.ext h)
  · rw [D.hPrimeEqQZero]
    refine le_trans ?_ (D.hPowerLower5 α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [hStepTEqPow, ← pow_mul]
    exact pow_le_pow_right₀ hOneLeT hKMulCfLeC
  · rw [hsY, hsn, hStepTEqPow]
    have h0 := D.hNZeroLower
    have hBetaTPowBound : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.beta_pos.le (pow_nonneg hTPos.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by omega)) (pow_nonneg hTPos.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ hOneLeBetaT (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hKMulCfLeC)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.beta_pos.le (pow_nonneg hTPos.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left hBetaTPowBound hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (neZero_m0 D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (instNeZeroFirstModulus D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (instNeZeroPrimeModulus D α).out
    have e : commonModulus = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.hQFactorization α).trans (congrArg (· * D.v' α) (D.hModulusProduct α))
    have hle : D.N₀ * D.u α ≤ commonModulus := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hLogProductLe : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (commonModulus : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (commonModulus : ℝ) := mul_le_mul_of_nonneg_left hLogProductLe (Nat.cast_nonneg _)
      _ ≤ D.z := D.hCardMulLogQLeZ
      _ ≤ D.sc.T := D.hZLeT5
      _ ≤ s.T := hTLeStepT


theorem reduceToModulus_nondegenerate (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus) (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus)
    (hX : Uniform2 (fun o i => X i o)) (i : κ × Fin D.N) : Uniform2 (reduceToModulus D X i) := by
  haveI := neZero_m0 D
  have hA : ∀ j : κ × Fin D.N, targetModulus j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.hModulusProduct j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, commonModulus = targetModulus j.1 * D.v' j.1 := fun j => D.hQFactorization j.1
  have ht := ZeroEstimates.Field.nondegenerate_pi_mid_outer_split (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (targetModulus := fun j : κ × Fin D.N => targetModulus j.1) hA hq hX
  have hi := (nondegenerate_family_iff.1 ht).1 i
  exact (nondegenerate_pair_iff (E := reduceToModulus D X i)
    (E' := fun o => outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end Reduction26

theorem exists_threshold_gram_le_inv (hH : BandApproximantExists L) (hR : PerturbationDistanceBound L) :
    ∃ cF : ℕ, ∀ {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {targetModulus : κ → ℕ}
      [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus] (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : InfiniteDepthScaling, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.innerScale.T → w.HasBalancedWitness cF s D.g →
    ∀ (J : ∀ α, w.VanishingWeightsFamily s (D.M α) (fun τ' => (twoConjugateRectangles D.σ (D.g.intervalRect (D.iA α) (D.tA α)) ((D.hConstants2 α).towerRect (D.iA α)) τ').toBoundedStep)) (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus), Uniform2 (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      pairing2 (w.sumVanishingWeights (J i.1) (reduceToModulus D X i)) (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) D.N₀ (w.galoisIntegerLift 1 (reduceToModulus D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := Reduction26.normalization_gram_le_inv_T hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ targetModulus _ commonModulus _ D hcF hk hc s hsn hsY hSqrtNonneg12 hSecondBound15 J X hX i
  exact hcf D hcF hk hc s hsn hsY hSqrtNonneg12 hSecondBound15 J i.1 (reduceToModulus D X i) (Reduction26.reduceToModulus_nondegenerate D X hX i)

end CompositeModulusEstimates
end ZeroEstimates.Field.Quantitative2
