/- Reading edition
Uses nonexpansion under four successive box additions to transfer a partition
approximation estimate to a split profile cone sum with additional error S⁻².
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.J.JointResidueDecomposition
public import P.Zeta.S.SplitProfileShiftChains
public import P.Zeta.S.SplitDigitReconstructionBounds
public import P.ZeroEstimates.I.IndexEquivalenceInvariance

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.ProfileSplitting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_four_box_add_le {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (u v a b c d : X) :
    dist ((((u ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ((((v ⊞₂ a) ⊞₂ b) ⊞₂ c) ⊞₂ d) ≤ dist u v := by
  have h1 := dist_box_eq_of_compatible (((u ⊞₂ a) ⊞₂ b) ⊞₂ c) d (((v ⊞₂ a) ⊞₂ b) ⊞₂ c) d
  have h2 := dist_box_eq_of_compatible ((u ⊞₂ a) ⊞₂ b) c ((v ⊞₂ a) ⊞₂ b) c
  have h3 := dist_box_eq_of_compatible (u ⊞₂ a) b (v ⊞₂ a) b
  have h4 := dist_box_eq_of_compatible u a v a
  simp only [dist_self, add_zero] at h1 h2 h3 h4
  linarith

open Classical in
theorem dist_approx_le_of_growth_scale {w : Setup2 L} {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : HasUniformProfileBounds ω S n a)
    (hσ : 2 * (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S) {q q' : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] (hq : w.SizeParams ω S n q) (hq' : w.SizeParams ω S n q') (hqScaledLe : ∀ α, (q' α : ℝ) * S ^ 20 ≤ q α)
    (hEventually17 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q' α)
    {θ T : ℝ≥0} (hθ : (θ : ℝ) ≤ S) (hTS : (T : ℝ) = S)
    {Z : SampleDomain → (α : σ) → ResidueVector w.D (q α)} {X' : SampleDomain → (α : σ) → ResidueVector w.D (q' α)} {I I' : Finset CoordSlot}
    (hd : Disjoint I I') (hPairZXPrime : Uniform2 (pair2 Z X')) (hZDeterminedByRestriction : determinedBy Z (restrictTo I)) (hZSpec3 : determinedBy (restrictTo I) Z)
    (hXI : determinedBy X' (restrictTo I')) (hIX : determinedBy (restrictTo I') X') {y₀ : w.W.M.F} {f₀ : Nat.Primes → ℝ}
    (hSpec17 : ∀ P ∈ ω.S, ∀ E : σ × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.Bounds5 P n (tau2 S) E (scaledComponent w fun α o => shiftByElement (w.galoisConjugateBasis 1) (Z o α) (lift2 (w.galoisConjugateBasis 1) (X' o α))) →
        dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) E) ≤ f₀ P)
    (y : w.W.M.F) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.Bounds5 P n (4 * tau2 S) E (scaledComponent w fun γ o => Split2.pairFamily Z X' γ o) ∧
      (dist (w.reduce2 P y) ((((w.reduce2 P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂
          T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I') ≤ S⁻¹ ^ 8 →
        dist (w.reduce2 P y) (w.toBase5.coneSum2 P n (splitProfiles a θ P) E) ≤ f₀ P + S⁻¹ ^ 2) := by
  classical
  have hHundredLeS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hω : w.Support2 ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_le_pow_two_of_fixed_squares
  have hProductCardLeS : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have := (Nat.cast_nonneg (Fintype.card (σ × (L ≃ₐ[ℚ] L))) : (0 : ℝ) ≤ _); linarith
  have hcard : (Fintype.card σ : ℝ) ≤ S := by
    have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have h1 : (Fintype.card σ : ℝ) ≤ Fintype.card (σ × (L ≃ₐ[ℚ] L)) := by
      rw [Fintype.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ hG
    linarith
  have hTauNonneg : 0 ≤ ZeroEstimates.tau2 S := by unfold ZeroEstimates.tau2; positivity
  have hTauLeTenth : ZeroEstimates.tau2 S ≤ 1 / 10 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    unfold ZeroEstimates.tau2
    calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 10 := by rw [pow_one]; linarith
  have hSTauLeHundredth : S * ZeroEstimates.tau2 S ≤ 1 / 100 := by
    have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
    have : S * ZeroEstimates.tau2 S = S⁻¹ ^ 19 := by unfold ZeroEstimates.tau2; field_simp
    rw [this]
    calc S⁻¹ ^ 19 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
      _ ≤ 1 / 100 := by rw [pow_one]; linarith
  have hTauLeSTau : ZeroEstimates.tau2 S ≤ S * ZeroEstimates.tau2 S := le_mul_of_one_le_left hTauNonneg (by linarith)
  have hOneLeSTwentieth : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
  have hRatioLeTau : ∀ x y : ℝ, 0 ≤ x → x * S ^ 20 ≤ y → x / y ≤ ZeroEstimates.tau2 S := by
    intro x y hx hxy
    rcases eq_or_lt_of_le hx with hx0 | hx0
    · rw [← hx0, zero_div]; exact hTauNonneg
    have hy : 0 < y := lt_of_lt_of_le (by positivity) hxy
    rw [div_le_iff₀ hy]
    unfold ZeroEstimates.tau2
    rw [inv_pow]
    calc x = (S ^ 20)⁻¹ * (x * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * y := mul_le_mul_of_nonneg_left hxy (by positivity)
  have hSp : P ∈ w.SubFamily := hω hP
  have hSevenLePrime : 7 ≤ (P : ℕ) := ω.primeGe P hP
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.2.ne_zero⟩
  have hZNondeg : Uniform2 Z := (nondegenerate_pair_iff.1 hPairZXPrime).1
  have hXPrimeNondeg : Uniform2 X' := (nondegenerate_pair_iff.1 hPairZXPrime).2.1
  have hQPrimeLeQ : ∀ α, (q' α : ℝ) ≤ q α := fun α =>
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hOneLeSTwentieth).trans (hqScaledLe α)
  have hQPrimeLarge : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact hEventually17 α P hP
  have hRatioPrimeLe : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ ZeroEstimates.tau2 S := fun α =>
    hRatioLeTau _ _ (by positivity) (hQPrimeLarge α)
  have hRatioLe3 : ∀ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ ZeroEstimates.tau2 S := fun α =>
    hRatioLeTau _ _ (by positivity) ((hQPrimeLarge α).trans (hQPrimeLeQ α))
  have hCardQPrimeDivQLeSTau : ∀ α, (Fintype.card w.D : ℝ) * q' α / q α ≤ S * ZeroEstimates.tau2 S := fun α => by
    rw [mul_div_assoc]
    exact mul_le_mul hD (hRatioLeTau _ _ (Nat.cast_nonneg _) (hqScaledLe α)) (by positivity) hS0.le
  have hScaledPrimePowLeQ : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q α := fun α => by
    rw [Nat.cast_pow]; exact (hq α).2 P hP
  have hScaledPrimePowLeQPrime : ∀ α, 4 * (((P : ℕ) ^ n : ℕ) : ℝ) * S ^ 20 ≤ q' α := fun α => by
    rw [Nat.cast_pow]; exact (hq' α).2 P hP
  obtain ⟨Θ, thetaAux, _, _, _, _, _, _, dec, enc, F, F', Q, Q', hinj, hInjective, hDecomp, hDecompAux, hU, hPointAux, hXPoly⟩ :=
    exists_joint_residue_decomposition hPairZXPrime (m := (P : ℕ) ^ n) (fun α => ZeroEstimates.Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQ α))
      (fun α => ZeroEstimates.Split2.le_of_scaled_le hHundredLeS (hScaledPrimePowLeQPrime α))
  have hDecompEstimate := DigitReconstruction.bounds_sum_elim_integer_lift w hSp hDecomp hDecompAux hU (t := 4 * ZeroEstimates.tau2 S)
    (fun α => (hPointAux α).trans ((hRatioLe3 α).trans (by linarith)))
    (fun α => (hXPoly α).trans ((hRatioPrimeLe α).trans (by linarith)))
  refine ⟨_, hDecompEstimate, fun hInput => ?_⟩
  obtain ⟨hA, -, hLogBound⟩ := id ha
  have hStepAtP : ∀ i, IsDecreasingProfile n (a P i) := (hA P hP).1
  have hCoeffLeS : ∀ i j μ, (a P i j μ : ℝ) ≤ S := (hA P hP).2
  have hNLogPLeS : (n : ℝ) * Real.log P ≤ S := hLogBound P hP
  have hPrimePowLeQ : ∀ α, ∀ P' ∈ ω.S, (P' : ℕ) ^ n ≤ q α := fun α P' hP' =>
    ZeroEstimates.Split2.le_of_scaled_le hHundredLeS (by rw [Nat.cast_pow]; exact (hq α).2 P' hP')
  have hQLowerAll : ∀ α, ∀ P' ∈ ω.S, (Fintype.card w.D : ℝ) * (P' : ℝ) ^ n * S ^ 20 ≤ q α := fun α P' hP' =>
    (hEventually17 α P' hP').trans (hQPrimeLeQ α)
  obtain ⟨-, -, htP⟩ := shift_chain_of_modulus_bounds (by linarith) hω ha hPrimePowLeQ hQLowerAll
    (X := fun α o => shiftByElement (w.galoisConjugateBasis 1) (Z o α) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o α))) (Split2.nondegenerate_shiftByElement (w.galoisConjugateBasis 1) hPairZXPrime)
  obtain ⟨-, -, -, E'', hEDoublePrimeSpec⟩ := htP P hP
  obtain ⟨hSu, hSuAux⟩ := DigitReconstruction.shifted_frame_mismatch_le w hSp hDecomp hDecompAux hPairZXPrime hU hPointAux hXPoly
  have hNLogPNonneg : 0 ≤ (n : ℝ) * Real.log P :=
    mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (Nat.Prime.one_lt P.2).le))
  have hSqrtTermNonneg : ∀ t h : ℝ, 0 ≤ hKBound6 t h := fun t h => Real.sqrt_nonneg _
  have h1 : dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2)) ≤
      f₀ P + S⁻¹ ^ 4 := by
    have hPointMismatch : ∀ i : σ × (L ≃ₐ[ℚ] L), prob (fun o => E'' i o ≠ evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2) ≤
        ZeroEstimates.tau2 S + (ZeroEstimates.tau2 S + ZeroEstimates.tau2 S + S * ZeroEstimates.tau2 S) := fun i =>
      (ZeroEstimates.Split2.mismatch_triangle (E'' i)
        (fun o => w.evalOrZero P n (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1)
          (shiftByElement (w.galoisConjugateBasis 1) (Z o i.1) (ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (X' o i.1)))))
        (fun o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2)).trans
          (add_le_add (hEDoublePrimeSpec.2 i) ((hSuAux i.1 i.2).trans (by linarith [hRatioLe3 i.1, hRatioPrimeLe i.1, hCardQPrimeDivQLeSTau i.1])))
    have hPointEstimate := w.toBase5.dist_conePoint_le_of_prob_ne P hStepAtP hCoeffLeS hEDoublePrimeSpec.1 hSu (by positivity) (by linarith) hPointMismatch
    have hPointDistBound : dist (w.toBase5.coneSum2 P n (a P) E'')
        (w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2)) ≤ S⁻¹ ^ 4 := by
      refine hPointEstimate.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProductCardLeS (by linarith))
        (hSqrtTermNonneg _ _)).trans ?_)
      exact ApproximationErrorBounds.approximationError_scaled_le hHundredLeS (by positivity) (by linarith) hNLogPNonneg hNLogPLeS
    calc dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2))
        ≤ dist (w.reduce2 P y₀) (w.toBase5.coneSum2 P n (a P) E'') + dist (w.toBase5.coneSum2 P n (a P) E'')
            (w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2)) :=
          dist_triangle _ _ _
      _ ≤ f₀ P + S⁻¹ ^ 4 := add_le_add (hSpec17 P hP E'' hEDoublePrimeSpec) hPointDistBound
  have hInvSPowLeOne : S⁻¹ ^ 19 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hct : (Fintype.card σ : ℝ) * ZeroEstimates.tau2 S ≤ S⁻¹ ^ 19 := by
    calc (Fintype.card σ : ℝ) * ZeroEstimates.tau2 S ≤ S * ZeroEstimates.tau2 S := mul_le_mul_of_nonneg_right hcard hTauNonneg
      _ = S⁻¹ ^ 19 := by unfold ZeroEstimates.tau2; field_simp
  have hSumDivQLeInvSPow : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => hRatioLe3 α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have hSumDivQPrimeLeInvSPow : ∑ α, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q' α ≤ S⁻¹ ^ 19 :=
    (Finset.sum_le_sum fun α _ => hRatioPrimeLe α).trans (by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hct)
  have hSplitZ := Split2.entropy_and_log_card_le hZNondeg hS0.le (fun α => (hq α).1) hcard
  have hSplitXPrime := Split2.entropy_and_log_card_le hXPrimeNondeg hS0.le (fun α => (hq' α).1) hcard
  have hLogCopySumCardNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ResidueVector w.D (q α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hLogCopySumPrimeCardNonneg : 0 ≤ Real.log (Fintype.card ((α : σ) → ResidueVector w.D (q' α))) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
  have hSplitAtP := (w.conjugate_reduction_bijective hSp n).1
  have hη := (DigitReconstruction.dist_partition_element_pair_le (w.core P).W' (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) hSplitAtP
    hZNondeg hinj (nondegenerate_pair_iff.1 hU).1 hPointAux (hSumDivQLeInvSPow.trans hInvSPowLeOne)).trans
      (ZeroEstimates.Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumDivQLeInvSPow hLogCopySumCardNonneg hSplitZ.2)
  have hRhoEstimate := (DigitReconstruction.dist_partition_element_pair_le (w.core P).W' (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) hSplitAtP
    hXPrimeNondeg hInjective (nondegenerate_pair_iff.1 hU).2.1 hXPoly (hSumDivQPrimeLeInvSPow.trans hInvSPowLeOne)).trans
      (ZeroEstimates.Split2.two_aux_le_inv_pow_six hHundredLeS (Finset.sum_nonneg fun α _ => by positivity) hSumDivQPrimeLeInvSPow hLogCopySumPrimeCardNonneg hSplitXPrime.2)
  have hNondegPair4 : Uniform2 (pair2 (pair2 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2) Q)
      (pair2 (fun o (i : σ × (L ≃ₐ[ℚ] L)) => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2) Q')) := by
    let copySumEquiv : ResidueVector w.D ((P : ℕ) ^ n) ≃ ((L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      Equiv.ofBijective _ (w.conjugate_reduction_bijective hSp n)
    let Φ : (σ → ResidueVector w.D ((P : ℕ) ^ n)) ≃ (σ × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) :=
      (Equiv.arrowCongr (Equiv.refl σ) copySumEquiv).trans (Equiv.curry _ _ _).symm
    convert Locality.nondegenerate_comp_equiv hU
      ((Φ.prodCongr (Equiv.refl _)).prodCongr (Φ.prodCongr (Equiv.refl _))) using 1 <;> (funext o; rfl)
  have hCoeffLeT : ∀ i j μ, a P i j μ ≤ T := fun i j μ => by
    rw [← NNReal.coe_le_coe, hTS]; exact hCoeffLeS i j μ
  have h3 := w.toBase5.dist_threshold_split_le P hSevenLePrime (θ := θ) hStepAtP (fun i μ => hCoeffLeT i 0 μ) hCoeffLeT hd hZNondeg.1 hXPrimeNondeg.1 hZDeterminedByRestriction hZSpec3
    hXI hIX hNondegPair4 hη hRhoEstimate
    (f := fun i z => w.evalOrZero P n (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (z i.1)))
    (f' := fun i z => w.evalOrZero P n (i.2 • ZeroEstimates.Field.lift2 (w.galoisConjugateBasis 1) (z i.1))) (τ' := ZeroEstimates.tau2 S) hTauNonneg (by linarith)
    (fun i => (DigitReconstruction.frame_mismatch_le_decode_error w hSp hDecomp (Q := Q) i.1 i.2).trans ((hPointAux i.1).trans (hRatioLe3 i.1)))
    (fun i => (DigitReconstruction.frame_mismatch_le_decode_error w hSp hDecompAux (Q := Q') i.1 i.2).trans ((hXPoly i.1).trans (hRatioPrimeLe i.1)))
  have h4 : 4 * S * Fintype.card (σ × (L ≃ₐ[ℚ] L)) * hKBound6 (2 * ZeroEstimates.tau2 S) (n * Real.log P) ≤ S⁻¹ ^ 4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hProductCardLeS (by linarith)) (hSqrtTermNonneg _ _)).trans ?_
    exact scaled_entropy_error_le_inv_pow hHundredLeS (by positivity) (by linarith) hNLogPNonneg hNLogPLeS
  have hsplit : w.toBase5.coneSum2 P n (splitProfiles a θ P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n)
        (Sum.elim (fun α => F o α) (fun α => F' o α) i.1) i.2) =
      w.toBase5.coneSum2 P n (fun i j μ => min (a P i j μ) θ) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2) ⊞₂
        w.toBase5.coneSum2 P n (fun i j μ => a P i j μ - θ) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2) := by
    have hIndexConditionAtP := ((uniform_bounds_split_profiles ha hσ θ).1 P hP).1
    rw [← ZeroEstimates.Setup2.layered_digit_sum_family_reindex w.toBase5 P n (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)).symm hIndexConditionAtP hDecompEstimate.1]
    rw [ZeroEstimates.Setup2.cone_sum_sum_type_split w.toBase5 P hSevenLePrime (fun k => hIndexConditionAtP _) ?_]
    · rfl
    · convert Locality.nondegenerate_comp_equiv hDecompEstimate.1
        (Equiv.arrowCongr (Equiv.sumProdDistrib σ σ (L ≃ₐ[ℚ] L)) (Equiv.refl (ZMod ((P : ℕ) ^ n)))) using 1 <;>
        (funext o; rfl)
  rw [hsplit]
  have h2 := dist_four_box_add_le (w.reduce2 P y₀)
    (w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2))
    (θ • partitionValue (w.A.res P) X') (T • partitionValue (w.A.res P) Z) (T • indexElement (w.A.res P) I) (θ • indexElement (w.A.res P) I')
  have hfin := ZeroEstimates.Split2.graded_piece_map_le (f := f₀ P) hHundredLeS θ.2 hθ
  have hFourPointTriangle := dist_triangle4 (w.reduce2 P y)
    ((((w.reduce2 P y₀ ⊞₂ θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂ T • indexElement (w.A.res P) I) ⊞₂
      θ • indexElement (w.A.res P) I')
    ((((w.toBase5.coneSum2 P n (a P) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2 + evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2) ⊞₂
      θ • partitionValue (w.A.res P) X') ⊞₂ T • partitionValue (w.A.res P) Z) ⊞₂ T • indexElement (w.A.res P) I) ⊞₂ θ • indexElement (w.A.res P) I')
    (w.toBase5.coneSum2 P n (fun i j μ => min (a P i j μ) θ) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F o i.1) i.2) ⊞₂
      w.toBase5.coneSum2 P n (fun i j μ => a P i j μ - θ) (fun i o => evalBasisCoords (w.galoisConjugateBasis 1) (DigitReconstruction.rho2 w P hSp n) (F' o i.1) i.2))
  rw [hTS] at h3
  have h5 := hFourPointTriangle.trans (add_le_add (add_le_add hInput h2) h3)
  have hCombinedBound := h5.trans (add_le_add (add_le_add le_rfl h1)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h4 (by norm_num))))
  exact hCombinedBound.trans hfin

end ZetaTheory.GridApproximation.ProfileSplitting
