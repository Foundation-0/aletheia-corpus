/- Reading edition
Proves that scaling commutes with box sums, stacks, pullbacks and saturated lifts up to
zero error. It also checks the three-node configuration is admissible and combines node
families with a controlled approximation error.
-/

module
public import P.Zeta.N.NodeGradedFamiliesAndPrimeEvaluations
public import P.Zeta.S.StackedPushCompatibility
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.P.ProjectiveNodeInterpolation
public import P.Zeta.E.ErrorLevelArithmetic
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.B.BoxSumFoldIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

namespace NodeCombination

theorem controlled_approx_trans {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlled_approx_mono {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e) (he : e ≤ e') :
    ControlledApprox y y' e' := fun X hX => (h X hX).trans he

theorem smul_finsetBoxSum {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • coneSum s x = coneSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_box, ih]

theorem smul_comap_stack_approx_zero {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : isBalancedMap f) (G : ∀ α, StructuralData w (Γ α)) :
    ControlledApprox (StructuralData.smul c (comap2 f hf (StructuralData.stack G))) (comap2 f hf (StructuralData.stack fun α => StructuralData.smul c (G α))) 0 := by
  intro X _
  show dist (c • coneSum Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (coneSum Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [smul_finsetBoxSum, dist_self]

theorem saturated_lift_comap_commute {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : isBalancedMap f) (z : Fin k → StructuralData w Γ) :
    ControlledApprox (TransferCertificate.averagedStructuralData hν pt t R fun v => comap2 f hf (z v)) (comap2 f hf (TransferCertificate.averagedStructuralData hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

theorem admissible_zero_one_two_point : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem nodeChoices_abs_le_two (i : Fin 3) : ∀ u : ℤ, nodeChoices i = some u → |u| ≤ 2 := by
  intro u hu
  fin_cases i <;> simp [nodeChoices] at hu <;> subst hu <;> norm_num

end NodeCombination

open NodeCombination in
theorem combineNodes_controlled_approx {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] [Nonempty Φ] {m k : ℕ}
    {q q' : ℕ} [NeZero q] [NeZero q'] {a : Φ → ℕ → ℝ → ℝ≥0} (hst : ∀ φ, IsDecreasingProfile sc.n (a φ))
    (ha : ∀ φ j μ, a φ j μ ≤ 1) (J : ∀ φ, w.VanishingWeights sc q (a φ))
    (hMKLe : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : 3 ^ m * (m + 1) * (q' : ℝ) * sc.T ^ 10 ≤ q)
    (hLogBound28 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q') {ϖ : ℝ≥0} (hTLeVarpi : sc.T ≤ ϖ) (hVarpiLeG : (ϖ : ℝ) ≤ sc.G)
    {R' R₁ : ℕ} (hR' : (ϖ : ℝ) * sc.G ^ 2 ≤ R') (hR₁ : Fintype.card Φ * R' ≤ R₁) :
    ControlledApprox (combineNodes ϖ R₁ fun v => GradedFlag.pushNodeFamily (fun _ : Φ × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Φ × Fin (m + 1) => q) (rootNodeWeight k v) fun α => J α.1))
      (comap2 (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q')
        (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
        (StructuralData.stack fun φ => singleWeightNodeFamily m k (J φ) q' ϖ R'))
      (PrimePowerApproximation.lowDigitSum sc 6) ∧
    ∀ v : IntegralProjectivePoint, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Φ × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Φ × Fin (m + 1) => q) (rootNodeWeight k v) fun α => J α.1))) (R₁ / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := by
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hScaled8.1
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hVarpiPosNN : (0 : ℝ≥0) < ϖ := by exact_mod_cast hVarpiPos
  have hKNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hSumLeT : ∀ v : IntegralProjectivePoint, ((nodeWeight v : ℝ≥0) : ℝ) + m + ((rootNodeWeight k v : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro v
    cases v <;> simp [nodeWeight, rootNodeWeight] <;> linarith
  have hUnitFinCardBound : (Fintype.card (Unit × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
    linarith
  have hRLe : R' ≤ R₁ := le_trans (Nat.le_mul_of_pos_left R' Fintype.card_pos) hR₁
  have hG' : sc.G ^ 2 ≤ (R' : ℝ) / ϖ := by
    rw [le_div_iff₀ hVarpiPos, mul_comm]
    exact hR'
  have hG₁ : sc.G ^ 2 ≤ (R₁ : ℝ) / ϖ :=
    hG'.trans (div_le_div_of_nonneg_right (by exact_mod_cast hRLe) hVarpiPos.le)
  refine ⟨?_, fun v hv => SieveParams.FilteredShiftedMono.filteredShifted_mono_radius
    (GradedFlag.pushed_family_witt_filtered (Q := fun _ : Φ × Fin (m + 1) => q) (Q' := fun _ : Φ × Fin (m + 1) => q') hScaled8 v hv
      (rootNodeWeight k v) (nodeWeight v) (hSumLeT v) (fun α => J α.1) (fun _ => hq') (fun _ => hLogBound28) hnm) hG₁⟩
  have hz : ∀ (i : Fin 3) (φ : Φ), HasUniformBoundedApproximation (StructuralData.smul (nodeWeight (nodeChoices i))
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') (nodeChoices i) (rootNodeWeight k (nodeChoices i))
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k (nodeChoices i)) fun _ => J φ)))
      ((R' : ℝ) / ϖ) (PrimePowerApproximation.lowDigitSum sc 5) := fun i φ =>
    SieveParams.FilteredShiftedMono.filteredShifted_mono_radius
      (GradedFlag.pushed_family_witt_filtered (Q := fun _ : Unit × Fin (m + 1) => q) (Q' := fun _ : Unit × Fin (m + 1) => q') hScaled8
        (nodeChoices i) (nodeChoices_abs_le_two i) (rootNodeWeight k (nodeChoices i)) (nodeWeight (nodeChoices i)) (hSumLeT _) (fun _ => J φ)
        (fun _ => hq') (fun _ => hLogBound28) hUnitFinCardBound) hG'
  have h1 : ∀ v : IntegralProjectivePoint, ControlledApprox
      (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Φ × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Φ × Fin (m + 1) => q) (rootNodeWeight k v) fun α => J α.1)))
      (comap2 (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q')
        (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
        (StructuralData.stack fun φ => StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
          (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J φ)))) 0 := by
    intro v
    have e1 := GradedFlag.controlledApprox_pushed (q' := fun _ : Φ × Fin (m + 1) => q') v (rootNodeWeight k v)
      (stack_split_reindex_approx (q := fun _ : Φ × Fin (m + 1) => q)
        (fun α => StructuralData.smul (((m - (α.2 : ℕ) : ℕ) : ℝ≥0) + rootNodeWeight k v) (J α.1).toRationalApproximantFamily.toStructuralData))
    have e2 := GradedFlag.pushed_stack_controlled (q := fun _ : Φ × Fin (m + 1) => q) (q' := fun _ : Φ × Fin (m + 1) => q') v
      (rootNodeWeight k v) (fun φ => StructuralData.stack fun β : Unit × Fin (m + 1) =>
        StructuralData.smul (((m - (β.2 : ℕ) : ℕ) : ℝ≥0) + rootNodeWeight k v) (J φ).toRationalApproximantFamily.toStructuralData)
    have approxSmul := ControlledApprox.smul (nodeWeight v) (controlled_approx_trans e1 e2)
    have approxComp := controlled_approx_trans approxSmul (smul_comap_stack_approx_zero (nodeWeight v) _ (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
      (fun φ => GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') v (rootNodeWeight k v)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k v) fun _ => J φ)))
    exact controlled_approx_mono approxComp (by simp)
  have s2 := ControlledApprox.smul 3 (ControlledApprox.averagedStructuralData three_injective admissible_zero_one_two_point (by norm_num) hVarpiPosNN R₁ fun i => h1 (nodeChoices i))
  have approxThree := ControlledApprox.smul 3 (saturated_lift_comap_commute three_injective (1, 0) ϖ R₁ _
    (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
    fun i => StructuralData.stack fun φ => StructuralData.smul (nodeWeight (nodeChoices i)) (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') (nodeChoices i)
      (rootNodeWeight k (nodeChoices i)) (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k (nodeChoices i)) fun _ => J φ)))
  have approxSmulThree := ControlledApprox.smul 3 (ControlledApprox.comap2 (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
    (averaged_stack_close three_injective admissible_zero_one_two_point (by norm_num) hVarpiPosNN hR₁ _ fun i φ => hz i φ))
  have approxTransfer := smul_comap_stack_approx_zero 3 _ (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : Φ × Fin (m + 1) => q'))
    (fun φ => TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R' fun i => StructuralData.smul (nodeWeight (nodeChoices i))
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (m + 1) => q') (nodeChoices i) (rootNodeWeight k (nodeChoices i))
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (m + 1) => q) (rootNodeWeight k (nodeChoices i)) fun _ => J φ)))
  refine controlled_approx_mono (controlled_approx_trans (controlled_approx_trans (controlled_approx_trans s2 approxThree) approxSmulThree) approxTransfer) ?_
  obtain ⟨flagData, flagSpec, -, -, -, -⟩ := GradedFlag.Approximation15.error_level_chain_bounds hScaled8
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by rw [GradedFlag.Approximation15.error_level_eq_rpow]; exact Real.rpow_nonneg (by linarith) _
  have hInvTLe : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [GradedFlag.Approximation15.error_level_eq_rpow, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hinv : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le (by linarith) hTLeVarpi
  have hC : (Fintype.card Φ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine le_trans ?_ hnm
    exact_mod_cast Fintype.card_le_of_surjective Prod.fst fun φ => ⟨(φ, 0), rfl⟩
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have hInvVarpiNonneg : 0 ≤ 1 / (ϖ : ℝ) := by positivity
  have m1 : PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card Φ ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hLowDigitNonneg]
  have hInvVarpiCardLe : 1 / (ϖ : ℝ) * Fintype.card Φ ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 := by
    nlinarith [mul_le_mul_of_nonneg_left hC hInvVarpiNonneg, mul_le_mul_of_nonneg_right (hinv.trans hInvTLe)
      (le_trans zero_le_one (le_trans (by exact_mod_cast Fintype.card_pos) hC))]
  have hLowDigitNonneg2 : 0 ≤ PrimePowerApproximation.lowDigitSum sc 6 := by rw [GradedFlag.Approximation15.error_level_eq_rpow]; exact Real.rpow_nonneg (by linarith) _
  have hd : (2 : ℝ) / ϖ = 2 * (1 / ϖ) := by ring
  have hd' : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
  push_cast
  rw [hd, hd']
  nlinarith [hinv, flagSpec]

end ZetaTheory.Full2
