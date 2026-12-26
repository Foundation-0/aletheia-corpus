/- Reading edition
Collects numeric bounds on scale parameters, node coordinates and log products, then
proves that single and split node families satisfy filtered-shift regularity and
asymptotic monotonicity with explicit constants.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.S.ScaledStackTransferCertificate
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.ScaledLiftTransferCertificate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ZetaTheory.Full2.NodeFamilyRegularity
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem filteredShifted_mono_radius2 {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R R' o : ℝ} (h : HasUniformBoundedApproximation y R o) (hR : R ≤ R') :
    HasUniformBoundedApproximation y R' o := fun X hX => by
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hR, hd⟩

theorem nodeChoices_abs_le_two_aux (i : Fin 3) : ∀ u : ℤ, nodeChoices i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [nodeChoices] at hu <;> subst hu <;> norm_num

theorem nodeScale_le_four (v : IntegralProjectivePoint) : (nodeWeight v : ℝ) ≤ 4 := by
  cases v <;> norm_num [nodeWeight]

theorem admissible_zero_one_two_at_infinity : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

theorem node_coords_abs_le {a : ℝ} (ha : 2 ≤ a) :
    (∀ v, (|(![0, 1, 2] : Fin 3 → ℤ) v| : ℝ) ≤ a) ∧ (|((1, 0) : ℤ × ℤ).1| : ℝ) ≤ a ∧
      (|((1, 0) : ℤ × ℤ).2| : ℝ) ≤ a := by
  refine ⟨fun v => ?_, ?_, ?_⟩
  · fin_cases v <;> simp <;> linarith
  · simp; linarith
  · simp; linarith

theorem sixty_div_T_le_digitSum {sc : InfiniteDepthScaling} (hT : (3600 : ℝ) ≤ sc.T) : 60 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hs0 : 0 < sc.T ^ ((1 / 3 : ℝ) ^ 5) := Real.rpow_pos_of_pos hTPos _
  have e : PrimePowerApproximation.lowDigitSum sc 5 = (sc.T ^ ((1 / 3 : ℝ) ^ 5))⁻¹ := by
    show sc.T ^ (-((1 / 3 : ℝ) ^ 5)) = _
    exact Real.rpow_neg hTPos.le _
  have hsr : sc.T ^ ((1 / 3 : ℝ) ^ 5) ≤ Real.sqrt sc.T := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hSixtyLeSqrtT : 60 ≤ Real.sqrt sc.T := by
    have h : Real.sqrt 3600 = 60 := by
      rw [show (3600 : ℝ) = 60 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [← h]
    exact Real.sqrt_le_sqrt hT
  have hSqrtTMulSelf : Real.sqrt sc.T * Real.sqrt sc.T = sc.T := Real.mul_self_sqrt hTPos.le
  rw [e, div_le_iff₀ hTPos, inv_mul_eq_div, le_div_iff₀ hs0]
  nlinarith [mul_le_mul_of_nonneg_right hSixtyLeSqrtT (Real.sqrt_nonneg sc.T)]

theorem three_mul_error_le_ten_digitSum {sc : InfiniteDepthScaling} (hT : (3600 : ℝ) ≤ sc.T) :
    3 * (3 * PrimePowerApproximation.lowDigitSum sc 5 + 20 / sc.T) ≤ 10 * PrimePowerApproximation.lowDigitSum sc 5 := by
  have h := sixty_div_T_le_digitSum hT
  have e : 3 * (20 / sc.T) = 60 / sc.T := by ring
  linarith

theorem T_ge_3600 {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) : (3600 : ℝ) ≤ sc.T :=
  calc (3600 : ℝ) ≤ 10 ^ 4 := by norm_num
    _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ sc.T := hScaled8.1

theorem G_pow_le_succ {sc : InfiniteDepthScaling} (hT : (1 : ℝ) ≤ sc.T) (hTLeG : sc.T ≤ sc.G) (n : ℕ) : sc.G ^ n ≤ sc.G ^ (n + 1) :=
  pow_le_pow_right₀ (hT.trans hTLeG) (Nat.le_succ n)

theorem log_prod_const_le (m q : ℕ) :
    Real.log (∏ _α : Unit × Fin (m + 1), (q : ℝ)) ≤ (m + 1) * Real.log q := by
  simp [Finset.prod_const, Real.log_pow]

theorem asympMonotone_smul_nodeFamily {Φ : Type} [Fintype Φ] [DecidableEq Φ] {m : ℕ} {q q' : Φ × Fin (m + 1) → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) {k : ℝ} (hρ : (ρ₀ : ℝ) ≤ k)
    (Y : StructuralData w (∀ α, ZMod (q α))) {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    AsympMonotone (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily q' v ρ₀ Y)) S (8 * (m + k)) 0 := by
  refine asympMonotone_mono (asympMonotone_smul3 (nodeWeight v) (GradedFlag.asympMonotone_pushed (q' := q') v ρ₀ Y hS)) ?_ (by simp)
  have h4 := nodeScale_le_four v
  have h0 : (0 : ℝ) ≤ nodeWeight v := NNReal.coe_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hRhoZeroNonneg : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg _
  calc (nodeWeight v : ℝ) * (2 * ((m : ℝ) + ρ₀)) ≤ 4 * (2 * ((m : ℝ) + k)) :=
        mul_le_mul h4 (by linarith) (by positivity) (by norm_num)
    _ = 8 * (m + k) := by ring

theorem asympMonotone_combine_three {Γ : Type} [Fintype Γ] {sc : InfiniteDepthScaling} (hT : (1 : ℝ) ≤ sc.T) {ϖ : ℝ≥0} (hTLe12 : sc.T ≤ ϖ) (R : ℕ)
    {z : Fin 3 → StructuralData w Γ} {S Λ : ℝ} (h : ∀ v, AsympMonotone (z v) S Λ 0) :
    AsympMonotone (StructuralData.smul 3 (averagedStructuralData three_injective (1, 0) ϖ R z)) S (3 * Λ) (6 / sc.T) := by
  have hϖ : (0 : ℝ) < ϖ := by linarith
  have hVarpiPos2 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  refine asympMonotone_mono (asympMonotone_smul3 3 (asympMonotone_saturated three_injective admissible_zero_one_two_at_infinity (by norm_num) hVarpiPos2 R h)) (by norm_num) ?_
  have : (2 : ℝ) / ϖ ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) hTLe12
  have e : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hSixDivTEq : 6 / sc.T = 3 * (2 / sc.T) := by ring
  rw [e, hSixDivTEq]
  linarith

end ZetaTheory.Full2.NodeFamilyRegularity

namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem single_node_family_regularity {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {m k : ℕ} (hMKLe : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} (hst : IsDecreasingProfile sc.n a) (ha : ∀ j μ, a j μ ≤ 1) {q q' : ℕ} [NeZero q] [NeZero q']
    (J : w.VanishingWeights sc q a) (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (hLogBound28 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (hTLe12 : sc.T ≤ ϖ) (hLeG3 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4) :
    TransferCertificate.HasUniformPathApproximation (singleWeightNodeFamily m k J q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * PrimePowerApproximation.lowDigitSum sc 5) ∧
    TransferCertificate.AsympMonotone (singleWeightNodeFamily m k J q' ϖ R) ((m + 1) * Real.log q) (24 * (m + k)) (6 / sc.T) ∧
    ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hT : (3600 : ℝ) ≤ sc.T := NodeFamilyRegularity.T_ge_3600 hScaled8
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hLogQPrimeBound : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have hLogQLeTRoot : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hGSqLe3 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hVarpiPos]
    linarith
  have hBoundedOption : ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J))) (sc.G ^ 4) (sc.G ^ 20)
        (1 / sc.T) ∧
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro v hWitness
    have hρ : (rootNodeWeight k v : ℝ) ≤ k := by cases v <;> simp [rootNodeWeight]
    have hc : (nodeWeight v : ℝ) + m + rootNodeWeight k v ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith [NodeFamilyRegularity.nodeScale_le_four v]
    exact ⟨GradedFlag.Approximation15.scaled_stack_transfer_cert hScaled8 v hWitness (nodeWeight v) (rootNodeWeight k v) hc (fun _ => J) (fun _ _ => hQ)
        (fun _ => hq') (fun _ => hLogQLeTRoot) hcard,
      NodeFamilyRegularity.filteredShifted_mono_radius2 (GradedFlag.pushed_family_witt_filtered hScaled8 v hWitness (rootNodeWeight k v) (nodeWeight v) hc (fun _ => J) (fun _ => hq')
        (fun _ => hLogBound28) hcard) hGSqLe3⟩
  refine ⟨?_, ?_, fun v hWitness => (hBoundedOption v hWitness).2⟩
  · unfold singleWeightNodeFamily combineNodes
    refine pathApprox_mono (LiftTransferCertificate.transfer_certificate_of_scaled_lift (o := PrimePowerApproximation.lowDigitSum sc 5) hScaled8 three_injective le_rfl (by push_cast; linarith)
      NodeFamilyRegularity.admissible_zero_one_two_at_infinity (NodeFamilyRegularity.node_coords_abs_le (by linarith)) ϖ hTLe12 hLeG3 R hRLe11 _
      (fun i => (hBoundedOption _ (NodeFamilyRegularity.nodeChoices_abs_le_two_aux i)).2) (fun i => (hBoundedOption _ (NodeFamilyRegularity.nodeChoices_abs_le_two_aux i)).1))
      (NodeFamilyRegularity.G_pow_le_succ hOneLeT5 sc.threshold_le_half 4) (NodeFamilyRegularity.G_pow_le_succ hOneLeT5 sc.threshold_le_half 30) (NodeFamilyRegularity.three_mul_error_le_ten_digitSum hT)
  · unfold singleWeightNodeFamily combineNodes
    refine asympMonotone_mono (NodeFamilyRegularity.asympMonotone_combine_three hOneLeT5 hTLe12 R fun i => NodeFamilyRegularity.asympMonotone_smul_nodeFamily (nodeChoices i) (rootNodeWeight k (nodeChoices i))
      (k := k) (by cases nodeChoices i <;> simp [rootNodeWeight]) _ (NodeFamilyRegularity.log_prod_const_le m q)) (by linarith) le_rfl

theorem split_node_family_regularity {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {g : ExtendedGridPoint} {f : ℕ → ℕ} (hFLe5 : ∀ i, f i ≤ sc.n) {r k m : ℕ}
    (hr : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ)) {Q q' : ℕ} [NeZero Q] [NeZero q']
    (J₁ : ∀ α, w.VanishingWeights sc Q (suffixGridProfile g f r k α)) (family8 : ∀ α, w.VanishingWeights sc Q (prefixGridProfile g f r m α))
    (hQ : 3 ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogBound28 : Real.log Q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q')
    (hΛ : sc.G ^ 100 ≤ sc.ω.Λ) {ϖ : ℝ≥0} (hTLe12 : sc.T ≤ ϖ) (hLeG3 : (ϖ : ℝ) ≤ sc.G)
    {R : ℕ} (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R) (hRLe11 : (R : ℝ) ≤ sc.G ^ 4) :
    TransferCertificate.HasUniformPathApproximation (splitNodeFamily r k m J₁ family8 q' ϖ R) (sc.G ^ 5) (sc.G ^ 31) (10 * PrimePowerApproximation.lowDigitSum sc 5) ∧
    TransferCertificate.AsympMonotone (splitNodeFamily r k m J₁ family8 q' ϖ R) ((r + 1) * Real.log Q) (24 * r) (6 / sc.T) := by
  have hT : (3600 : ℝ) ≤ sc.T := NodeFamilyRegularity.T_ge_3600 hScaled8
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hLogQPrimeBound : 0 ≤ Real.log q' := Real.log_natCast_nonneg q'
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul]
    push_cast
    linarith
  have hGSqLe3 : sc.G ^ 2 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hVarpiPos]
    linarith
  have hc : ∀ v : IntegralProjectivePoint, (nodeWeight v : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := fun v => by
    have := NodeFamilyRegularity.nodeScale_le_four v
    push_cast
    linarith
  have hStdNone : TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight none) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') none 0
        (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 family8))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight none) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') none 0
        (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 family8))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
    have hWitness : ∀ u : ℤ, (none : IntegralProjectivePoint) = some u → |u| ≤ 2 := fun u h => by cases h
    exact ⟨GradedFlag.Approximation15.scaled_stack_transfer_cert hScaled8 none hWitness (nodeWeight none) 0 (hc none) family8 (fun _ _ => hQ)
        (fun _ => hq') (fun _ => hLogUpperQLeTRoot) hcard,
      NodeFamilyRegularity.filteredShifted_mono_radius2 (GradedFlag.pushed_family_witt_filtered hScaled8 none hWitness 0 (nodeWeight none) (hc none) family8 (fun _ => hq')
        (fun _ => hLogBound28) hcard) hGSqLe3⟩
  have hStdSome : ∀ u : ℤ, |u| ≤ 2 → TransferCertificate.HasUniformPathApproximation (StructuralData.smul (nodeWeight (some u)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q')
        (some u) 0 (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 J₁))) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T) ∧
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (some u)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') (some u) 0
        (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 J₁))) (R / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro u hu
    have hWitness : ∀ u' : ℤ, (some u : IntegralProjectivePoint) = some u' → |u'| ≤ 2 := fun u' h => by
      cases h
      exact hu
    exact ⟨GradedFlag.Approximation15.scaled_stack_transfer_cert hScaled8 (some u) hWitness (nodeWeight (some u)) 0 (hc (some u)) J₁ (fun _ _ => hQ)
        (fun _ => hq') (fun _ => hLogUpperQLeTRoot) hcard,
      NodeFamilyRegularity.filteredShifted_mono_radius2 (GradedFlag.pushed_family_witt_filtered hScaled8 (some u) hWitness 0 (nodeWeight (some u)) (hc (some u)) J₁
        (fun _ => hq') (fun _ => hLogBound28) hcard) hGSqLe3⟩
  have h2 : |(-2 : ℤ)| ≤ 2 := by norm_num
  have h1 : |(-1 : ℤ)| ≤ 2 := by norm_num
  have hMonoNone : AsympMonotone (StructuralData.smul (nodeWeight none) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') none 0
      (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 family8))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 :=
    NodeFamilyRegularity.asympMonotone_smul_nodeFamily none 0 (by simp) _ (NodeFamilyRegularity.log_prod_const_le r Q)
  have hSomeIntSmul : ∀ u : ℤ, AsympMonotone (StructuralData.smul (nodeWeight (some u)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (r + 1) => q') (some u) 0
      (GradedFlag.weightedStackFamily (Q := fun _ => Q) 0 J₁))) ((r + 1) * Real.log Q) (8 * (r + 0)) 0 := fun u =>
    NodeFamilyRegularity.asympMonotone_smul_nodeFamily (some u) 0 (by simp) _ (NodeFamilyRegularity.log_prod_const_le r Q)
  refine ⟨?_, ?_⟩
  · unfold splitNodeFamily combineNodes
    refine pathApprox_mono (LiftTransferCertificate.transfer_certificate_of_scaled_lift (o := PrimePowerApproximation.lowDigitSum sc 5) hScaled8 three_injective le_rfl (by push_cast; linarith)
      NodeFamilyRegularity.admissible_zero_one_two_at_infinity (NodeFamilyRegularity.node_coords_abs_le (by linarith)) ϖ hTLe12 hLeG3 R hRLe11 _ ?_ ?_)
      (NodeFamilyRegularity.G_pow_le_succ hOneLeT5 sc.threshold_le_half 4) (NodeFamilyRegularity.G_pow_le_succ hOneLeT5 sc.threshold_le_half 30) (NodeFamilyRegularity.three_mul_error_le_ten_digitSum hT)
    · intro i
      fin_cases i
      exacts [hStdNone.2, (hStdSome _ h2).2, (hStdSome _ h1).2]
    · intro i
      fin_cases i
      exacts [hStdNone.1, (hStdSome _ h2).1, (hStdSome _ h1).1]
  · unfold splitNodeFamily combineNodes
    refine asympMonotone_mono (NodeFamilyRegularity.asympMonotone_combine_three (Λ := 8 * ((r : ℝ) + 0)) hOneLeT5 hTLe12 R ?_) (by linarith) le_rfl
    intro i
    fin_cases i
    exacts [hMonoNone, hSomeIntSmul _, hSomeIntSmul _]

end ZetaTheory.Full2
