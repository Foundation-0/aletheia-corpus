/- Reading edition
States that under band approximation and perturbation hypotheses there is an exponent c
such that for balanced witnesses and imported chains, the Gram pairing of the normalized
lift against reduced partitions is at most 1/T.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.C.CombinedEstimateHypotheses
public import P.AuxiliaryBounds.I.ImportedChainOfRectangles
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.ZeroEstimates.F.FrobeniusSharesAndKernelPrimeSums
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.ZeroEstimates.B.BoxShrinkCouplingEstimate
public import P.AuxiliaryBounds.A.AffineChainPerturbationBounds
public import P.AuxiliaryBounds.A.AffineChainGramTransfer
public import P.AuxiliaryBounds.C.ChainGluingGramSmallness
public import P.AuxiliaryBounds.P.PrimeTransferChainConstruction
public import P.AuxiliaryBounds.G.GramStabilityUnderLiftChanges
public import P.AuxiliaryBounds.B.BoxSumNormAndZeroProfileGram
public import P.AuxiliaryBounds.G.GaloisApproximantEquivarianceAndNorms
public import P.AuxiliaryBounds.F.FieldApproximationBoundTransport
public import P.AuxiliaryBounds.B.BandApproximantExistence
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_uniform_partition_gram_bound (hH : BandApproximantExists L) (hR : PerturbationDistanceBound L) : ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    w.HasBalancedWitness c sc g →
    ∀ (p₀ : Place2 L), ((p₀.1.P : ℕ) ∈ ZeroEstimates.splitPrimes L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 →
    ∀ (C : ImportedChain g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∀ [NeZero (N₀ * u)] (J : w.VanishingWeightsFamily sc (N₀ * u) fun τ' => (C.S R τ').toBoundedStep) (X : SampleDomain → ResidueVector w.D (N₀ * u)),
      Uniform2 X →
      pairing2 (w.sumVanishingWeights J X) (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 X o)) ≤ 1 / sc.T := by
  obtain ⟨hBase, hAL⟩ := ZeroEstimates.Field.ChainGluingData.exists_level_data_digit_bound hR
  obtain ⟨cS, hS⟩ := exists_uniform_chain_realization hH hBase
  refine ⟨max cS 8, ?_⟩
  intro w sc g hGAdmissible p₀ hp₀ hP0Spec R τ₀ τ₁ hTauSpec C N₀ u hN₀ hcop hu hM hLogLt _ J X hX
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have he : sc.e ≤ (sc.T ^ 8)⁻¹ :=
    hGAdmissible.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (le_max_right _ _)))
  have hq₀ : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast p₀.1.P.2.one_lt.le
  have hOneLePow : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) :=
    Real.one_le_rpow hq₀ (by positivity)
  have hHundredLeU : (100 : ℝ) ≤ (u : ℝ) := by
    have hTPowBound4 : sc.T ≤ sc.T ^ max cS 8 := le_self_pow₀ hOneLeT (by omega)
    nlinarith
  have hOneLeN0 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
  have hThreeLeProd : (3 : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by push_cast; nlinarith
  have hOneLeLog : 1 ≤ Real.log ((N₀ * u : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hThreeLeProd
  have hCardEq : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = (Fintype.card w.D : ℝ) := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.galoisConjugateBasis 1)]
  have hd : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [hCardEq]
    exact le_trans (le_mul_of_one_le_right (by positivity) hOneLeLog) hLogLt
  have hLoc : Loc fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 X o) := by
    obtain ⟨I, hI⟩ := hX.1
    exact ⟨I, fun x y h => congrArg (fun t => coordReduce (w.galoisConjugateBasis 1) N₀ (lift2 (w.galoisConjugateBasis 1) t)) (hI h)⟩
  haveI : NeZero N₀ := ⟨by omega⟩
  have hCardLogLe : (Fintype.card w.D : ℝ) * Real.log (N₀ : ℝ) ≤ sc.T := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by positivity)) hLogLt
    have : (1 : ℝ) ≤ (u : ℝ) := by linarith
    push_cast; nlinarith
  have hcard : Real.log (Fintype.card (ResidueVector w.D N₀)) ≤ sc.T := by
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    exact hCardLogLe
  rcases Nat.eq_zero_or_pos R with hRZero | hStepBound11
  · subst hRZero
    have hz : ∀ τ', (C.S 0 τ').toBoundedStep = 0 := by
      intro τ'
      funext m μ
      simp [RectangleRepresentation.toBoundedStep, C.hInitZero]
    exact ZeroProfileEstimates.gram_partition_le_of_zero_profiles w J hz hX _ hLoc hcard he hd
  · have hGAdm : w.HasBalancedWitness cS sc g := Setup2.HasBalancedWitness.mono w (le_max_left _ _) hGAdmissible
    have hULower : sc.T ^ cS * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeT (le_max_left _ _)) (by positivity)) hu
    have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hGAdmissible.2.1.2.2.1
    have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
    have hYNonneg : 0 ≤ sc.Y := by linarith [(ZeroEstimates.InfiniteDepthScaling.scale_basic_bounds sc).1]
    have hProdLe : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hYNonneg _)) hM
    obtain ⟨sc', G, hGLen, G₀, e₀, ε₀, κ, hGProp, hEval, hAdmissible, hq, hMBound, hMSpec, hA, hT', hN1, hN2, hβ, heBound, hKappaPos, hκ,
      hELeHundredth, hScaleSpec4, hω, hn, hlo, hY, hScaleRelation, hee, hRescaleCondition, hRescaleBound, hMeasurable2, hnorm, hUniformBound12, J', hJ'⟩ :=
      hS w sc g hGAdm p₀ hp₀ hP0Spec R τ₀ τ₁ hTauSpec hStepBound11 C N₀ u hN₀ hcop hULower hProdLe hLogLt
    have hQZeroLower : ((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T) ≤ ((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T) := by
      rw [hq]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : 1 / sc'.T ≤ 1 / sc.T := one_div_le_one_div_of_le hTPos hScaleRelation
      linarith
    let C' : ImportedChain g sc'.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc'.T)) :=
      { S := C.S
        l := C.l
        Lw := C.Lw
        hPointwiseEq3 := C.hPointwiseEq3
        bounded9 := by rw [hn]; exact C.bounded9
        hInitZero := C.hInitZero
        parameter_bounds := by rw [hGLen]; exact fun r hr => (C.parameter_bounds r hr).trans hQZeroLower
        hStepUpdate := by rw [hGLen]; exact C.hStepUpdate
        hOtherFixed := by rw [hGLen]; exact C.hOtherFixed }
    have hCoprime : Nat.Coprime N₀ (G.q₀ : ℕ) := by rw [hq]; exact hcop
    have hMZeroPos : (0 : ℝ) < (G.M 0 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hProdPos : (0 : ℝ) < ((N₀ * u : ℕ) : ℝ) := by linarith
    have hCardLogM : (Fintype.card w.D : ℝ) * Real.log (G.M 0 : ℝ) ≤ sc.T :=
      le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log hMZeroPos (by exact_mod_cast hMBound)) (by positivity)) hLogLt
    have hGZero := G.integerLift_reduce_level (Nat.zero_le G.n)
    have hNondeg : Uniform2 fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o) := G.reduce_level_nondegenerate (Nat.zero_le G.n)
    have hLocN0 : Loc fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o) := by
      obtain ⟨I, hI⟩ := hNondeg.1
      refine ⟨I, fun x y h => ?_⟩
      have e := congrArg (lift2 (w.galoisConjugateBasis 1)) (hI h)
      have hx := congrFun hGZero x
      have hy := congrFun hGZero y
      beta_reduce at hx hy e
      rw [hx, hy] at e
      show coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 x) = coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 y)
      rw [e]
    have hHeightLe : H (fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o)) ≤ sc.T := (ZeroEstimates.entropy_le_log_card hLocN0).trans hcard
    have hStep : ∀ k, 0 < k → k < G.n → ∀ τ' : L ≃ₐ[ℚ] L,
        -κ ≤ pairing2 (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o))
          ((hEval (G.n - k) k τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M k) (G.largeRecursionAtLevel k o)) :=
      fun k _ hk τ' => hUniformBound12 _ _ hLocN0 hHeightLe _ _ _ _ (G.reduce_level_nondegenerate hk.le)
    have hMain := hAL w sc sc' g p₀ τ₀ τ₁ G C' G₀ e₀ ε₀ hAdmissible hT' hN1 hN2 hβ heBound (hGLen ▸ hStepBound11) hCardLogM hGProp hEval hnorm
      N₀ hCoprime hCardLogLe hA κ hKappaPos hκ hStep
    have hTauNonneg : 0 ≤ sc'.τ := sc'.eps_pos.le
    have hCardYLe : 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((N₀ * u : ℕ) : ℝ) :=
      hMeasurable2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hMBound) hTauNonneg)
    choose J₁ hJ₁ using fun τ' => Setup2.VanishingWeights.of_le_params w (J τ') hω hn hlo hY hScaleRelation hee hRescaleCondition hRescaleBound hCardYLe
    obtain ⟨X', hX', hpr⟩ := exists_box_shrink_coupling (w.galoisConjugateBasis 1) hMBound X hX
    have hρ : prob (fun o => w.galoisIntegerLift 1 X o ≠ w.galoisIntegerLift 1 X' o) ≤ sc'.τ / 4 :=
      hpr.trans ((div_le_iff₀ hProdPos).2 hMSpec)
    have hc : w.supportedSet ≤ sc'.T := by
      have hGTail := hGAdmissible.2.2.2
      rcases le_or_gt w.supportedSet 1 with h | h
      · linarith
      · have : w.supportedSet ≤ w.supportedSet ^ 10 := le_self_pow₀ h.le (by norm_num)
        linarith
    have hTransfer := gram_le_of_close_lifts w J₁ J' hc hMBound hX hX' hρ le_rfl (fun t => coordReduce (w.galoisConjugateBasis 1) N₀ t)
      (hcard.trans hScaleRelation)
    have hLift := GaloisApproximantBounds.gram_galois_sum_partition_eq w J' hX' hNondeg (fun x => coordReduce (w.galoisConjugateBasis 1) N₀ (lift2 (w.galoisConjugateBasis 1) x))
    have hF0 : partitionValue w.W ((fun x => coordReduce (w.galoisConjugateBasis 1) N₀ (lift2 (w.galoisConjugateBasis 1) x)) ∘ fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) =
        partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (G.largeRecursionAtLevel 0 o) := by
      congr 1
      funext o
      have hx := congrFun hGZero o
      beta_reduce at hx
      show coordReduce (w.galoisConjugateBasis 1) N₀ (lift2 (w.galoisConjugateBasis 1) (coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o))) = _
      rw [hx]
    have hCoeffEq : w.sumVanishingWeights J' (fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o)) =
        coneSum Finset.univ fun τ' => (hEval G.n 0 τ').Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M 0) (G.largeRecursionAtLevel 0 o) := by
      unfold Setup2.sumVanishingWeights
      simp only [hJ']
    have hm1 : w.sumVanishingWeights J₁ X = w.sumVanishingWeights J X := by
      unfold Setup2.sumVanishingWeights
      simp only [hJ₁]
    have h1 : pairing2 (w.sumVanishingWeights J' X') (partitionValue w.W ((fun t => coordReduce (w.galoisConjugateBasis 1) N₀ t) ∘ w.galoisIntegerLift 1 X')) ≤ 1 / (2 * sc.T) := by
      have e1 : pairing2 (w.sumVanishingWeights J' X') (partitionValue w.W ((fun t => coordReduce (w.galoisConjugateBasis 1) N₀ t) ∘ w.galoisIntegerLift 1 X')) =
          pairing2 (w.sumVanishingWeights J' X') (partitionValue w.W ((fun x => coordReduce (w.galoisConjugateBasis 1) N₀ (lift2 (w.galoisConjugateBasis 1) x)) ∘ X')) := rfl
      rw [e1, hLift, hF0, hCoeffEq, inner_comm]
      exact hMain
    have hOneLeCard : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
      rw [← hCardEq]
      exact_mod_cast Fintype.card_pos (α := L ≃ₐ[ℚ] L)
    have h2 : 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) := by
      have hx : 0 ≤ sc'.e * √sc'.T := mul_nonneg sc'.tPowInvPos.le (Real.sqrt_nonneg _)
      have hCardSqLe : 40 * (Fintype.card w.D : ℝ) ≤ 100 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith only [hOneLeCard]
      calc 40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T = (40 * (Fintype.card w.D : ℝ)) * (sc'.e * √sc'.T) := by
            ring
        _ ≤ (100 * (Fintype.card w.D : ℝ) ^ 2) * (sc'.e * √sc'.T) := mul_le_mul_of_nonneg_right hCardSqLe hx
        _ = 100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T := by ring
        _ ≤ 1 / (4 * sc.T) := hELeHundredth
    have hETSmall : 100 * sc.e * sc.T ≤ 1 := by
      have hTPowBound4 : sc.e * sc.T ^ 8 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 8)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have h7 : (100 : ℝ) ≤ sc.T ^ 7 := hHundredLeT.trans (le_self_pow₀ hOneLeT (by norm_num))
      have := mul_le_mul_of_nonneg_left h7 (mul_nonneg sc.tPowInvPos.le hTPos.le)
      linarith only [hTPowBound4, this]
    have hETSmallNew : 100 * sc'.e * sc'.T ≤ 1 := by
      have hHundredLeT2 : (100 : ℝ) ≤ sc'.T := sc'.hundred_le_T
      have h2' : sc'.e * sc'.T ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_right heBound (by positivity : (0 : ℝ) ≤ sc'.T ^ 2)
        rwa [inv_mul_cancel₀ (by positivity)] at this
      have := mul_le_mul_of_nonneg_left hHundredLeT2 (mul_nonneg sc'.tPowInvPos.le (by linarith : (0 : ℝ) ≤ sc'.T))
      linarith only [h2', this]
    have hn1 := GaloisApproximantBounds.norm_galois_approximant_sum_le w J hX
    have hn2 := GaloisApproximantBounds.norm_galois_sum_le_other_scale w J J' hX hX' hn hETSmall hETSmallNew
    have hsq : √sc.T ≤ sc.T :=
      (Real.sqrt_le_sqrt (by nlinarith only [hOneLeT] : sc.T ≤ sc.T ^ 2)).trans_eq (Real.sqrt_sq hTPos.le)
    have hNormSumLe : norm2 (w.sumVanishingWeights J₁ X) + norm2 (w.sumVanishingWeights J' X') ≤ 5 * sc.T ^ 2 := by
      rw [hm1]
      have a1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (2 * √sc.T) ≤ sc.T * (2 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) hTPos.le
      have a2 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (3 * √sc.T) ≤ sc.T * (3 * sc.T) :=
        mul_le_mul hd (by linarith) (by positivity) hTPos.le
      linarith only [hn1, hn2, a1, a2]
    have hf : ZeroEstimates.entropyScale (sc'.τ / 4) sc'.T ≤ 2 * (sc.T ^ 10)⁻¹ := by
      rw [hT']
      exact GaloisApproximantBounds.conditional_entropy_error_le_inv_pow hHundredLeT (by positivity) (by linarith)
    have h3 : 2 * ZeroEstimates.entropyScale (sc'.τ / 4) sc'.T * (norm2 (w.sumVanishingWeights J₁ X) + norm2 (w.sumVanishingWeights J' X')) ≤ 1 / (4 * sc.T) := by
      have hErrNonneg : 0 ≤ ZeroEstimates.entropyScale (sc'.τ / 4) sc'.T := Real.sqrt_nonneg _
      have hs0 : 0 ≤ norm2 (w.sumVanishingWeights J₁ X) + norm2 (w.sumVanishingWeights J' X') := add_nonneg (normOf_nonneg _) (normOf_nonneg _)
      have hErrMulLe : 2 * ZeroEstimates.entropyScale (sc'.τ / 4) sc'.T * (norm2 (w.sumVanishingWeights J₁ X) + norm2 (w.sumVanishingWeights J' X')) ≤
          2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) :=
        mul_le_mul (by linarith) hNormSumLe hs0 (by positivity)
      have h7 : (80 : ℝ) ≤ sc.T ^ 7 := by linarith [le_self_pow₀ hOneLeT (by norm_num : 7 ≠ 0)]
      have hArithLe : 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) ≤ 1 / (4 * sc.T) := by
        rw [show 2 * (2 * (sc.T ^ 10)⁻¹) * (5 * sc.T ^ 2) = 20 * sc.T ^ 2 / sc.T ^ 10 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        have := mul_le_mul_of_nonneg_left h7 (pow_pos hTPos 3).le
        linarith only [this]
      exact hErrMulLe.trans hArithLe
    have hsum : 1 / (2 * sc.T) + 1 / (4 * sc.T) + 1 / (4 * sc.T) = 1 / sc.T := by field_simp; ring
    rw [← hm1]
    have hGramLe : pairing2 (w.sumVanishingWeights J₁ X) (partitionValue w.W fun o => coordReduce (w.galoisConjugateBasis 1) N₀ (w.galoisIntegerLift 1 X o)) ≤
        pairing2 (w.sumVanishingWeights J' X') (partitionValue w.W ((fun t => coordReduce (w.galoisConjugateBasis 1) N₀ t) ∘ w.galoisIntegerLift 1 X')) +
          40 * (Fintype.card w.D : ℝ) * sc'.e * √sc'.T +
          2 * ZeroEstimates.entropyScale (sc'.τ / 4) sc'.T * (norm2 (w.sumVanishingWeights J₁ X) + norm2 (w.sumVanishingWeights J' X')) := hTransfer
    linarith

end ZeroEstimates.Field.Quantitative2
