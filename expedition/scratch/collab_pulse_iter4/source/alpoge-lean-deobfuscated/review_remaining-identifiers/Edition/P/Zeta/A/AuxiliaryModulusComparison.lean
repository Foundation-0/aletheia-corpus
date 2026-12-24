/- Reading edition
Combines the band and main approximation hypotheses to derive a comparison under auxiliary
modulus bounds, specified vanishing weights, and a restricted truncation radius.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.B.BranchSpaceFirstRowProportional
public import P.Zeta.L.LiftedStackCutEstimate
public import P.Zeta.S.ScaledStackCutEstimate
public import P.Zeta.B.BranchSpaceComparisonBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ThreeNodeApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.Filter

open Classical

theorem auxiliary_modulus_comparison (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    PrimePowerApproximation.isAdmissible2 sc →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.VanishingWeights sc Q₁ ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
      Le (liftAdd (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (combineNodes (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R') fun v =>
      GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)))
        (combineNodes (Real.toNNReal (2 / 5 * h)) modulus5 fun v =>
      GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
        ((C * r * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨e1, hA⟩ := BranchSpaceBounds.branchSpace_le_of_first_row_proportional hH hT
  obtain ⟨e2, hB⟩ := BranchSpaceBounds.lifted_stack_cut_bound hH hT
  obtain ⟨fThreshold, hF⟩ := BranchSpaceBounds.scaled_stack_cut_bound hH hT
  obtain ⟨gThreshold, hG⟩ := BranchSpaceBounds.inverse_height_le_scaled_sqrt_card hH hT
  refine ⟨max e1 (max e2 (max fThreshold gThreshold)), fun ce hce => ?_⟩
  obtain ⟨C1, hA⟩ := hA ce (by omega)
  obtain ⟨bConstant, hB⟩ := hB ce (by omega)
  obtain ⟨fConstant, hF⟩ := hF ce (by omega)
  obtain ⟨gConstant, hG⟩ := hG ce (by omega)
  refine ⟨max C1 (max bConstant (max fConstant gConstant)), fun C hC A => ?_⟩
  obtain ⟨c1, hA⟩ := hA C (le_trans (le_max_left _ _) hC) A
  obtain ⟨c2, hB⟩ := hB C (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hC) A
  obtain ⟨fWitness, hF⟩ := hF C (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  obtain ⟨gWitness, hG⟩ := hG C (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) hC) A
  refine ⟨max c1 (max c2 (max fWitness gWitness)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hη hHalf hq hLogTwoLe hq' hRadiusEstimate hRadiusUpper hε0 hEpsilonLeOne hD0 hD1 hR1 hPowNeZero hONonneg hOLeOne hDeltaNonneg hStepLe hStepAux hScaleSpec S Q₀ Q₁ _ _ hQNonneg hQLower hQAux hQRange3 hQStep hQUpper2 J R' hJSpec hRSpec
  have hAForV := fun v hWitness => hA c (by omega) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hη hHalf hq hLogTwoLe hq' hRadiusEstimate hRadiusUpper hε0 hEpsilonLeOne hD0 hD1 hR1 hPowNeZero hONonneg hOLeOne hDeltaNonneg hStepLe hStepAux hScaleSpec S Q₀ Q₁ hQNonneg hQLower hQAux hQRange3 hQStep hQUpper2 J R' hJSpec hRSpec v hWitness
  have hBForV := fun v hWitness => hB c (by omega) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hη hHalf hq hLogTwoLe hq' hRadiusEstimate hRadiusUpper hε0 hEpsilonLeOne hD0 hD1 hR1 hPowNeZero hONonneg hOLeOne hDeltaNonneg hStepLe hStepAux hScaleSpec S Q₀ Q₁ hQNonneg hQLower hQAux hQRange3 hQStep hQUpper2 J R' hJSpec hRSpec v hWitness
  have hFForV := fun v hWitness => hF c (by omega) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hη hHalf hq hLogTwoLe hq' hRadiusEstimate hRadiusUpper hε0 hEpsilonLeOne hD0 hD1 hR1 hPowNeZero hONonneg hOLeOne hDeltaNonneg hStepLe hStepAux hScaleSpec S Q₀ Q₁ hQNonneg hQLower hQAux hQRange3 hQStep hQUpper2 J R' hJSpec hRSpec v hWitness
  have hGAtC := hG c (by omega) Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hProdCompat hEnergy hr1 hrm hmn hSize hη hHalf hq hLogTwoLe hq' hRadiusEstimate hRadiusUpper hε0 hEpsilonLeOne hD0 hD1 hR1 hPowNeZero hONonneg hOLeOne hDeltaNonneg hStepLe hStepAux hScaleSpec S Q₀ Q₁ hQNonneg hQLower hQAux hQRange3 hQStep hQUpper2 J R' hJSpec hRSpec
  have hValueCases : ∀ i : Fin 3, nodeChoices i = some (-1) ∨ nodeChoices i = some (-2) ∨ nodeChoices i = none := by
    intro i
    fin_cases i <;> simp [nodeChoices]
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hScaleSpec.1
  have hHPos : 0 < h := lt_of_lt_of_le (pow_pos hTPos c) hProdCompat.hPowLeH
  have hϖ : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have hTripleSpec : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by simp, fun v => by simp⟩
  unfold combineNodes
  refine ZetaTheory.TransferCertificate.le_mono_error2 (ZetaTheory.TransferCertificate.le_smul (ZetaTheory.TransferCertificate.saturated_le_of_le three_injective hTripleSpec (by norm_num) hϖ
    (fun i => hAForV (nodeChoices i) (hValueCases i)) (fun i => hBForV (nodeChoices i) (hValueCases i))
    (fun i => hFForV (nodeChoices i) (hValueCases i))) 3) ?_
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  rw [h3, add_mul]
  linarith

end ZetaTheory.DefectVanishesOn.ThreeNodeApproximation
