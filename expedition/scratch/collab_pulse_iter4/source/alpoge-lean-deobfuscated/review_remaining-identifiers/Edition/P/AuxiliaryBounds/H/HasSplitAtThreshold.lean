/- Reading edition
Shows iterated box sums are nonexpanding in a complete CAT(0) cone, and splits each
profile into its part capped at θ and the excess, preserving the approximation property
with slightly worse bounds.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.N.NeZeroForSumElim
public import P.AuxiliaryBounds.G.GaloisDigitSplittingQuantitative
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.T.TruncationSplitParameterBounds
public import P.AuxiliaryBounds.S.SplittingVariablesIntoResidues
public import P.AuxiliaryBounds.T.ThresholdSplitDistanceBound
public import P.AuxiliaryBounds.F.FieldFourTermRationalApproximation
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.A.ApproximationErrorScaledBound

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
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem dist_box_four_right_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_box_eq_of_compatible (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_box_eq_of_compatible ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_box_eq_of_compatible (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_box_eq_of_compatible u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

theorem Setup2.Has2.split {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a) (hσ : 2 * (Fintype.card σ : ℝ) ≤ S)
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q')
    (hScaledLe14 : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α) {θ : ℝ≥0} (hθ : (θ : ℝ) ≤ S) {B e : ℝ} (hB : B ≤ 3 * G) (he : e ≤ 5 / 2)
    {β : L ≃ₐ[ℚ] L} (h : w.Has2 ω S n a β q B e) :
    w.Has2 ω S n (fun P => Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ)) β
      (Sum.elim q q') (B + S ^ 30) (e + 1 / S) := by
  classical
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.Support2 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_pow_two_of_fixed_squares
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card σ) : (0 : ℝ) ≤ _); linarith
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hTauLeTenth : tau2 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold tau2
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have hSTauLeOneHundredth : S * tau2 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * tau2 S = S⁻¹ ^ 19 := by unfold tau2; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have hTauLeSTau : tau2 S ≤ S * tau2 S := le_mul_of_one_le_left hTauNonneg (by linarith)
  obtain ⟨T, hTS⟩ : ∃ T : ℝ≥0, (T : ℝ) = S := ⟨S.toNNReal, Real.coe_toNNReal _ hS0.le⟩
  obtain ⟨Z, X', I, I', hd, hIndep, hSplitSpec, hDetermined, hXI, hIX⟩ := Split2.exists_indep_local_pair (D := w.D) q q'
  have hZNondeg : Uniform2 Z := (nondegenerate_pair_iff.1 hIndep).1
  have hXPrimeNondeg : Uniform2 X' := (nondegenerate_pair_iff.1 hIndep).2.1
  have hst' := ZeroEstimates.Split2.split_min_sub_preserves_bounds ha hσ θ
  have hSumQCondition : w.SizeParams ω S n (Sum.elim q q') := fun x => by
    cases x with
    | inl α => exact hq α
    | inr α => exact hq' α
  refine Setup2.has_of_integer_lift_approx hst' hω (X := fun γ o => Split2.pairFamily Z X' γ o) (Split2.nondegenerate_pairFamily hIndep) ?_
  obtain ⟨y₀, f₀, hy₀, hf₀, hYZeroSpec, hFZeroSpec⟩ :=
    h (fun α o => shiftByElement (w.galoisConjugateBasis β) (Z o α) (lift2 (w.galoisConjugateBasis β) (X' o α))) (Split2.nondegenerate_shiftByElement (w.galoisConjugateBasis β) hIndep)
  have hSplitZ := Split2.entropy_and_log_card_le hZNondeg hS0.le (fun α => (hq α).1) hcard
  have hSplitXPrime := Split2.entropy_and_log_card_le hXPrimeNondeg hS0.le (fun α => (hq' α).1) hcard
  have hEntropyI : H (restrictTo I) ≤ S ^ 2 := (entropy_le_of_measurable hZNondeg.1 hDetermined).trans hSplitZ.1
  have hEntropyIPrime : H (restrictTo I') ≤ S ^ 2 := (entropy_le_of_measurable hXPrimeNondeg.1 hIX).trans hSplitXPrime.1
  obtain ⟨y, hy, hYSpec⟩ := w.exists_rat_four_term_approx hreg hy₀ hB hZNondeg.1 hXPrimeNondeg.1 hSplitZ.1 hSplitXPrime.1 hEntropyI hEntropyIPrime hθ hTS.le
  have key : ∀ P ∈ ω.S, ∃ E : σ ⊕ σ → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.Bounds5 P n (4 * tau2 S) E (fun γ => w.galoisIntegerLift β (Split2.pairFamily Z X' γ)) ∧
      (dist (w.reduce2 P y) ((((w.reduce2 P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
          T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (Sum.elim (fun α i μ => min (a P α i μ) θ)
          (fun α i μ => a P α i μ - θ)) E) ≤ f₀ P + S⁻¹ ^ 2) := by
    intro P hP
    have hSp : P ∈ w.SubFamily := hω hP
    have hSevenLeP : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hrd : ∀ x : 𝓞 L, w.primePowerReduction P n x = w.reduction_exists P hSp n x := fun x => w.prime_power_reduction_eq_of_mem hSp n x
    have hρ : ∃ j, IsUnit (w.reduction_exists P hSp n (w.galoisConjugateBasis β j)) := by
      obtain ⟨j, hj⟩ := w.exists_is_unit_basis_image hSp β n
      exact ⟨j, by rwa [hrd] at hj⟩
    have hScaledPrimePowLeQ : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
      rw [Nat.cast_pow]; exact (hq α).2 P hP
    have hScaledPrimePowLeQPrime : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
      rw [Nat.cast_pow]; exact (hq' α).2 P hP
    have hPPowDivqLeTauQuarter : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ tau2 S / 4 := fun α =>
      ZeroEstimates.Split2.div_le_quarter_tau hS0 (Nat.cast_nonneg _) (hScaledPrimePowLeQ α)
    have hPPowDivqPrimeLeTauQuarter : ∀ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ tau2 S / 4 := fun α =>
      ZeroEstimates.Split2.div_le_quarter_tau hS0 (Nat.cast_nonneg _) (hScaledPrimePowLeQPrime α)
    have hqPrimeDivqLeTau : ∀ α, (q' α : ℝ) / q α ≤ tau2 S := fun α =>
      ZeroEstimates.Split2.div_le_tau hS0 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q' α))) (hScaledLe14 α)
    have hCardRatioLeSTau : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * tau2 S := fun α => by
      rw [mul_div_assoc]
      exact mul_le_mul hD (hqPrimeDivqLeTau α) (by positivity) hS0.le
    obtain ⟨Θ, thetaAux, _, _, _, _, _, _, dec, enc, F, F', Q, Q', hinj, hInjective, hDecomp, hDecompAux, hU, hPointAux, hXPoly⟩ :=
      Split2.exists_residue_decomposition2 (w.galoisConjugateBasis β) (w.reduction_exists P hSp n) hρ hIndep
        (fun α => ZeroEstimates.Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQ α)) (fun α => ZeroEstimates.Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQPrime α))
    have hSplitEstimate := Split2.isResidueApprox_pairFamily (w.galoisConjugateBasis β) (w.reduction_exists P hSp n) hDecomp hDecompAux hU hPointAux hXPoly (t := 4 * tau2 S)
      (fun α => (hPPowDivqLeTauQuarter α).trans (by linarith)) (fun α => (hPPowDivqPrimeLeTauQuarter α).trans (by linarith))
    have hSumFCondition : w.Bounds5 P n (4 * tau2 S) (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ)
        (fun γ => w.galoisIntegerLift β (Split2.pairFamily Z X' γ)) :=
      ⟨hSplitEstimate.1, fun γ => by simpa only [hrd] using hSplitEstimate.2 γ⟩
    refine ⟨_, hSumFCondition, fun hPremise => ?_⟩
    obtain ⟨-, -, htP⟩ := shift_chain_of_integer_lifts w (β := β) (by linarith) hω ha hq
      (X := fun α o => shiftByElement (w.galoisConjugateBasis β) (Z o α) (lift2 (w.galoisConjugateBasis β) (X' o α))) (Split2.nondegenerate_shiftByElement (w.galoisConjugateBasis β) hIndep)
    obtain ⟨hStepAtP, hBdryTrans, hnLog, E'', hEDoublePrimeAux⟩ := htP P hP
    obtain ⟨hSumU, hSplitAux⟩ := Split2.nondegenerate_sum_prob_bound (w.galoisConjugateBasis β) (w.reduction_exists P hSp n) hDecomp hDecompAux hIndep hU hPointAux hXPoly
    have hSumGatherError : ∀ α, prob (fun o => F o α + F' o α ≠
        w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (Z o α) (lift2 (w.galoisConjugateBasis β) (X' o α))))) ≤
        (((P : ℕ) ^ n : ℕ) : ℝ) / q α + (((P : ℕ) ^ n : ℕ) : ℝ) / q' α +
          (Fintype.card w.D : ℝ) * q' α / q α := fun α => by
      simpa only [hrd] using hSplitAux α
    have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log P :=
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
    have hSqrtTermNonneg : ∀ t h : ℝ, 0 ≤ hKBound6 t h := fun t h => Real.sqrt_nonneg _
    have h1 : dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α)) ≤ f₀ P + S⁻¹ ^ 4 := by
      have hESumError : ∀ α, prob (fun o => E'' α o ≠ F o α + F' o α) ≤
          tau2 S + (tau2 S / 4 + tau2 S / 4 + S * tau2 S) :=
        fun α => (ZeroEstimates.Split2.mismatch_triangle (E'' α)
          (fun o => w.primePowerReduction P n (lift2 (w.galoisConjugateBasis β) (shiftByElement (w.galoisConjugateBasis β) (Z o α) (lift2 (w.galoisConjugateBasis β) (X' o α)))))
          (fun o => F o α + F' o α)).trans
            (add_le_add (hEDoublePrimeAux.2 α) ((hSumGatherError α).trans (by linarith [hPPowDivqLeTauQuarter α, hPPowDivqPrimeLeTauQuarter α, hCardRatioLeSTau α])))
      have hSumUEstimate := w.toBase5.dist_conePoint_le_of_prob_ne P hStepAtP hBdryTrans hEDoublePrimeAux.1 hSumU (by positivity)
        (by linarith) hESumError
      have hImageDistBound : dist (w.toBase5.coneSum2 P n (a P) E'') (w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α)) ≤
          S⁻¹ ^ 4 := by
        refine hSumUEstimate.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith))
          (hSqrtTermNonneg _ _)).trans ?_)
        exact ApproximationErrorBounds.approximationError_scaled_le hHundredLeS (by positivity) (by linarith) hNLogPNonneg hnLog
      calc dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α))
          ≤ dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) E'') +
              dist (w.toBase5.coneSum2 P n (a P) E'') (w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α)) :=
            dist_triangle _ _ _
        _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (hFZeroSpec P hP E'' hEDoublePrimeAux) hImageDistBound
    have hFQNondeg : Uniform2 (pair2 F Q) := (nondegenerate_pair_iff.1 hU).1
    have hFPrimeQPrimeNondeg : Uniform2 (pair2 F' Q') := (nondegenerate_pair_iff.1 hU).2.1
    have hSumPPowDivqLe : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hPPowDivqLeTauQuarter α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ZeroEstimates.Split2.mul_quarter_tau_le hHundredLeS (Nat.cast_nonneg _) hcard)
    have hSumPPowDivqPrimeLe : ∑ α, (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
      (Finset.sum_le_sum fun α _ => hPPowDivqPrimeLeTauQuarter α).trans (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact ZeroEstimates.Split2.mul_quarter_tau_le hHundredLeS (Nat.cast_nonneg _) hcard)
    have hInvSPowLeOne : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    have hLogCopySumCardNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ResidueVector w.D (q α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hLogCopySumPrimeCardNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ResidueVector w.D (q' α))) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    have hη : dist (partitionValue (w.core P).W' Z) (partitionValue (w.core P).W' (pair2 F Q)) ≤ S⁻¹ ^ 6 :=
      (Split2.dist_partitionElement_le2 _ hZNondeg hinj hFQNondeg hPointAux (hSumPPowDivqLe.trans hInvSPowLeOne)).trans
        (ZeroEstimates.Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumPPowDivqLe hLogCopySumCardNonneg hSplitZ.2)
    have hPartitionDistLe : dist (partitionValue (w.core P).W' X') (partitionValue (w.core P).W' (pair2 F' Q')) ≤ S⁻¹ ^ 6 :=
      (Split2.dist_partitionElement_le2 _ hXPrimeNondeg hInjective hFPrimeQPrimeNondeg hXPoly (hSumPPowDivqPrimeLe.trans hInvSPowLeOne)).trans
        (ZeroEstimates.Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumPPowDivqPrimeLe hLogCopySumPrimeCardNonneg hSplitXPrime.2)
    have hALeT : ∀ α i μ, a P α i μ ≤ T := fun α i μ => by
      rw [← NNReal.coe_le_coe, hTS]; exact hBdryTrans α i μ
    have h3 := w.toBase5.dist_threshold_split_le P hSevenLeP (θ := θ) hStepAtP (fun α μ => hALeT α 0 μ) hALeT hd hZNondeg.1 hXPrimeNondeg.1 hSplitSpec hDetermined hXI hIX
      hU hη hPartitionDistLe
      (f := fun α z => w.reduction_exists P hSp n (lift2 (w.galoisConjugateBasis β) (z α)))
      (f' := fun α z => w.reduction_exists P hSp n (lift2 (w.galoisConjugateBasis β) (z α))) (τ' := tau2 S / 4) (by positivity)
      (by linarith)
      (fun α => (Split2.prob_component_ne_residue_le (w.galoisConjugateBasis β) (w.reduction_exists P hSp n) hDecomp hPointAux α).trans (hPPowDivqLeTauQuarter α))
      (fun α => (Split2.prob_component_ne_residue_le (w.galoisConjugateBasis β) (w.reduction_exists P hSp n) hDecompAux hXPoly α).trans (hPPowDivqPrimeLeTauQuarter α))
    have h4 : 4 * S * Fintype.card σ * hKBound6 (2 * (tau2 S / 4)) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcard (by linarith)) (hSqrtTermNonneg _ _)).trans ?_
      exact scaled_entropy_error_le_inv_pow hHundredLeS (by positivity) (by linarith) hNLogPNonneg hnLog
    have hsplit : w.toBase5.coneSum2 P n (Sum.elim (fun α i μ => min (a P α i μ) θ) (fun α i μ => a P α i μ - θ))
        (fun γ => Sum.elim (fun α o => F o α) (fun α o => F' o α) γ) =
        w.toBase5.coneSum2 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.toBase5.coneSum2 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α) :=
      ZeroEstimates.Setup2.cone_sum_sum_type_split w.toBase5 P hSevenLeP (hst'.1 P hP).1 hSplitEstimate.1
    rw [hsplit]
    have h2 := dist_box_four_right_le (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α))
      (θ • partitionValue (w.A.res P) X') (T • partitionValue (w.A.res P) Z) (T • indexElement (w.A.res P) I) (θ • indexElement (w.A.res P) I')
    have hfin := ZeroEstimates.Split2.graded_piece_map_le (f := f₀ P) hHundredLeS θ.2 hθ
    have hFourPointTriangle := dist_triangle4 (w.reduce2 P y)
      ((((w.reduce2 P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂ T • indexElement (w.A.res P) I) ⊞₂
        θ • indexElement (w.A.res P) I')
      ((((w.toBase5.coneSum2 P n (a P) (fun α o => F o α + F' o α) ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂
        T • partitionValue (w.A.res P) Z) ⊞₂ T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I')
      (w.toBase5.coneSum2 P n (fun α i μ => min (a P α i μ) θ) (fun α o => F o α) ⊞₂
          w.toBase5.coneSum2 P n (fun α i μ => a P α i μ - θ) (fun α o => F' o α))
    rw [hTS] at h3
    have h5 := hFourPointTriangle.trans (add_le_add (add_le_add hPremise h2) h3)
    have hCombinedBound := h5.trans (add_le_add (add_le_add le_rfl h1)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
    exact hCombinedBound.trans hfin
  choose! E hE hClosed4 using key
  refine w.rational_approx_of_local_closeness hreg (shift_chain_of_integer_lifts w (by linarith) hω hst' hSumQCondition (Split2.nondegenerate_pairFamily hIndep)) hy le_rfl E hE
    hf₀ (by linarith) hYZeroSpec ?_
  exact PrimeWeights2.ForMostGoodPrimes.mono ω hYSpec le_rfl fun P hP hg => hClosed4 P hP hg

end ZeroEstimates.Field.Quantitative2
