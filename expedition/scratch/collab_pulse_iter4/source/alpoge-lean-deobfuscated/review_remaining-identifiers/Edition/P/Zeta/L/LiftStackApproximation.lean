/- Reading edition
Develops transitivity, monotonicity and scalar compatibility of controlled approximations,
then proves existence of constants giving a lifted stack approximation under radius and
cascade hypotheses.
-/

module

public import P.Zeta.I.InterpolatedLayerProfiles
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.L.LayerFamilyLiftExistence
public import P.Zeta.T.ThreePointCombinationMonotonicity
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.Zeta.S.StackedPushCompatibility
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.E.ErrorLevelArithmetic
public import P.Zeta.B.BoxSumFoldIdentities
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.C.ControlledApproximationStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.averagedWeightProfile.LiftStackApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem controlled_trans {Γ : Type} [Fintype Γ] {y y' y'' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e)
    (h' : ControlledApprox y' y'' e') : ControlledApprox y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem controlled_approx_mono3 {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e e' : ℝ} (h : ControlledApprox y y' e) (he : e ≤ e') :
    ControlledApprox y y' e' := fun X hX => (h X hX).trans he

theorem smul_box_sum {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • coneSum s x = coneSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_box, ih]

theorem controlled_approx_smul_comap_stack {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)] {Γ' : Type}
    [Fintype Γ'] (c : ℝ≥0) (f : Γ' → ∀ α, Γ α) (hf : isBalancedMap f) (G : ∀ α, StructuralData w (Γ α)) :
    ControlledApprox (StructuralData.smul c (comap2 f hf (StructuralData.stack G))) (comap2 f hf (StructuralData.stack fun α => StructuralData.smul c (G α))) 0 := by
  intro X _
  show dist (c • coneSum Finset.univ fun α => (G α).Y fun o => f (X o) α)
    (coneSum Finset.univ fun α => c • (G α).Y fun o => f (X o) α) ≤ 0
  rw [smul_box_sum, dist_self]

theorem controlled_approx_lift_comap {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) (f : Γ' → Γ) (hf : isBalancedMap f) (z : Fin k → StructuralData w Γ) :
    ControlledApprox (TransferCertificate.averagedStructuralData hν pt t R fun v => comap2 f hf (z v)) (comap2 f hf (TransferCertificate.averagedStructuralData hν pt t R z)) 0 := by
  intro X _
  exact (dist_self _).le

end ZetaTheory.SieveParams.averagedWeightProfile.LiftStackApprox

namespace ZetaTheory.SieveParams.averagedWeightProfile

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem exists_lift_stack_approx : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {modulus7 Q : ℕ} [NeZero modulus7] [NeZero Q] {R₀ : ℕ},
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 → ModulusBounds2 β r sc radius3 US modulus7 Q →
    scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ (J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η))
      (vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc modulus7 (segmentStepProfile h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))),
      ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)) (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) →
        ControlledApprox (threePointCombination h Q R₀ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
          (TransferCertificate.comap2 (splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv _)
            (StructuralData.stack fun α => matrixBlock h η β r k₀ Q vanishingFamily α)) (PrimePowerApproximation.lowDigitSum sc 6) := by
  obtain ⟨minExponent, hWitness3⟩ := exists_layer_family_approx
  refine ⟨max minExponent 1, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc modulus7 Q _ _ R₀ hN hR hS hR₀ hR0Bound2 J vanishingFamily hJSpec
  obtain ⟨-, -, -, hLastBound⟩ := hWitness3 hN (hR.mono (le_max_left minExponent 1)) hS J
  have hFourK : PrimePowerApproximation.isAdmissible2 sc := hR.env.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hFourK.1
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTwoLeFactor : (2 : ℝ) ≤ (shiftedLevelCount β r : ℝ) := by
    have : 2 ≤ shiftedLevelCount β r := by unfold shiftedLevelCount; have := hN.one_le_r; omega
    exact_mod_cast this
  have hTLeH : sc.T ≤ h := by
    have h1 : sc.T ^ (max minExponent 1) ≤ h := hR.env.threshold_le_half
    have h2 : sc.T ≤ sc.T ^ (max minExponent 1) := le_self_pow₀ hOneLeT (by omega)
    linarith
  have hLogHeightMulNonneg : 0 ≤ scaledHeight2 h * shiftedLevelCount β r := by unfold scaledHeight2; have := hN.h_pos; positivity
  have hLogHeightMulCoe : ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) = scaledHeight2 h * shiftedLevelCount β r := Real.coe_toNNReal _ hLogHeightMulNonneg
  have hTLeLogHeightMul : sc.T ≤ ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) := by
    rw [hLogHeightMulCoe]; unfold scaledHeight2; nlinarith
  have hLogHeightMulPos : (0 : ℝ≥0) < Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) := by
    have : (0 : ℝ) < ((Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) : ℝ≥0) : ℝ) := by linarith
    exact_mod_cast this
  set t : ℝ≥0 := Real.toNNReal (scaledHeight2 h * shiftedLevelCount β r) with htDef2
  have htRealPos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hLogHeightMulPos
  have hG₀ : sc.G ^ 2 ≤ (R₀ : ℝ) / t := by
    rw [le_div_iff₀ htRealPos, hLogHeightMulCoe]; nlinarith [sq_nonneg sc.G]
  have hGK : sc.G ^ 2 ≤ (roundingRadius h β r sc : ℝ) / t := by
    rw [le_div_iff₀ htRealPos, hLogHeightMulCoe]
    have hc := Nat.le_ceil (scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2)
    have : (roundingRadius h β r sc : ℝ) = (⌈scaledHeight2 h * shiftedLevelCount β r * sc.G ^ 2⌉₊ : ℝ) + 2 := by
      unfold roundingRadius; push_cast; ring
    rw [this]; nlinarith
  set M : ℕ := Fintype.card (GridParameters Φ β r) with hMDef
  have hMLeTPow : (M : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hR.env.hMLePow
  have hK1 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hProdCardLeM : Fintype.card (Φ × Fin (r + 1)) ≤ M :=
    Fintype.card_le_of_surjective Prod.fst fun a => ⟨(a, 0), rfl⟩
  have hz : ∀ (v : Fin 3) (α : Φ × Fin (r + 1)), HasUniformBoundedApproximation (StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q) (some (threePoints v)) (2 * r : ℝ≥0)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7) (2 * r : ℝ≥0) fun b => vanishingFamily (α, b.2))))
      ((roundingRadius h β r sc : ℝ) / t) (PrimePowerApproximation.lowDigitSum sc 5) := by
    intro v α
    haveI : Nonempty Φ := ⟨α.1⟩
    have hWeightAddLeM : segmentDegree β r + 2 * r + 1 ≤ M := by
      have e : M = Fintype.card Φ * (r + 1) * (segmentDegree β r + 1) := by
        rw [hMDef]; simp only [GridParameters, Fintype.card_prod, Fintype.card_fin]
      have h1 : 1 ≤ Fintype.card Φ := Fintype.card_pos
      have h2 : 1 ≤ segmentDegree β r := Nat.ceil_pos.2 (by have := hN.betaPos; have := hN.one_le_r; positivity)
      rw [e]
      calc segmentDegree β r + 2 * r + 1 ≤ (r + 1) * (segmentDegree β r + 1) := by
            nlinarith [Nat.le_mul_of_pos_right r h2]
        _ ≤ Fintype.card Φ * (r + 1) * (segmentDegree β r + 1) := by
            rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ h1
    have hWeightAddLeTPow : ((segmentDegree β r : ℝ) + 2 * r + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have : ((segmentDegree β r : ℝ) + 2 * r + 1) ≤ (M : ℝ) := by exact_mod_cast hWeightAddLeM
      linarith
    have hCoeffAbs : ∀ u : ℤ, some (threePoints v) = some u → |u| ≤ 2 := by
      intro u hu
      fin_cases v <;> simp [threePoints] at hu <;> subst hu <;> norm_num
    have hInvFactorLeOne : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have : (1 : ℝ≥0) ≤ (shiftedLevelCount β r : ℝ≥0) := by
        have : (2 : ℝ≥0) ≤ (shiftedLevelCount β r : ℝ≥0) := by exact_mod_cast hTwoLeFactor
        exact le_trans (by norm_num) this
      exact_mod_cast inv_le_one_of_one_le₀ this
    have hρ : (((shiftedLevelCount β r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) + (segmentDegree β r : ℕ) + ((2 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      push_cast at hInvFactorLeOne ⊢
      linarith
    have hQ' : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q := by
      have hs := hS.2.2.2.2
      have hTauQNonneg : 0 ≤ sc.τ * Q := mul_nonneg sc.tauPos.le (Nat.cast_nonneg _)
      rcases le_or_gt 0 (10 * sc.Y ^ sc.n) with ha | ha
      · nlinarith
      · nlinarith
    have hQLe : (Q : ℝ) ≤ modulus7 := by
      have hs := hS.1
      have hQNonneg : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ segmentDegree β r := one_le_pow₀ (by norm_num)
      have h5 : (1 : ℝ) ≤ (segmentDegree β r + 1 : ℝ) := by linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ _)]
      have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
      have h7 : (1 : ℝ) ≤ (4 : ℝ) ^ segmentDegree β r * (segmentDegree β r + 1) * sc.T ^ 10 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h4 h5) hOneLeTPowTen
      nlinarith
    have hLogSumLeTPow : Real.log modulus7 + Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
      have := Real.log_le_log hQPos hQLe
      linarith [hS.2.2.2.1]
    have hnm : (Fintype.card (Unit × Fin (segmentDegree β r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, one_mul, Nat.cast_add, Nat.cast_one]
      have : (0 : ℝ) ≤ 2 * r := by positivity
      linarith
    exact SieveParams.FilteredShiftedMono.filteredShifted_mono_radius
      (GradedFlag.pushed_family_witt_filtered (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7)
        (Q' := fun _ : Unit × Fin (segmentDegree β r + 1) => Q) hFourK (some (threePoints v)) hCoeffAbs (2 * r : ℝ≥0)
        ((shiftedLevelCount β r : ℝ≥0)⁻¹) hρ (fun b => vanishingFamily (α, b.2)) (fun _ => hQ') (fun _ => hLogSumLeTPow) hnm) hGK
  have hControlledApprox : ∀ i : Fin 3, ControlledApprox (coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q
      (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
      (comap2 (splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv _) (StructuralData.stack fun α =>
        StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
          (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q) (some (threePoints i)) (2 * r : ℝ≥0)
            (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7) (2 * r : ℝ≥0) fun b => vanishingFamily (α, b.2)))))
      (PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M) := by
    intro i
    have e1 := ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => Q) (some (threePoints i)) (2 * r : ℝ≥0) hJSpec)
    have e2 := GradedFlag.controlledApprox_pushed (q' := fun _ : GridParameters Φ β r => Q) (some (threePoints i)) (2 * r : ℝ≥0)
      (Full2.NodeCombination.stack_split_reindex_approx (q := fun _ : GridParameters Φ β r => modulus7)
        (fun x => StructuralData.smul (((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (vanishingFamily x).toRationalApproximantFamily.toStructuralData))
    have hScaleComparison := GradedFlag.pushed_stack_controlled (q := fun _ : GridParameters Φ β r => modulus7) (q' := fun _ : GridParameters Φ β r => Q)
      (some (threePoints i)) (2 * r : ℝ≥0) (fun α => StructuralData.stack fun b : Unit × Fin (segmentDegree β r + 1) =>
        StructuralData.smul (((segmentDegree β r - (b.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) (vanishingFamily (α, b.2)).toRationalApproximantFamily.toStructuralData)
    have hScaledApprox := ControlledApprox.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹) (LiftStackApprox.controlled_trans e2 hScaleComparison)
    have hInvFactorSmul := LiftStackApprox.controlled_approx_smul_comap_stack ((shiftedLevelCount β r : ℝ≥0)⁻¹) _
      (TransferCertificate.uniform_fibers_equiv (GradedFlag.splitByRowEquiv fun _ : GridParameters Φ β r => Q))
      (fun α => GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q) (some (threePoints i)) (2 * r : ℝ≥0)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7) (2 * r : ℝ≥0) fun b => vanishingFamily (α, b.2)))
    refine LiftStackApprox.controlled_approx_mono3 (LiftStackApprox.controlled_trans (LiftStackApprox.controlled_trans e1 hScaledApprox) hInvFactorSmul) ?_
    have hDenomPos : (0 : ℝ) < (shiftedLevelCount β r : ℝ) := by linarith
    push_cast
    field_simp
    simp
  have c1 := averaged_close_of_radius_le threePoints_injective admissiblePoint_threePoints (by norm_num) hLogHeightMulPos
    (le_max_left R₀ (Fintype.card (Φ × Fin (r + 1)) * roundingRadius h β r sc))
    (fun i => coordinateSetoid (Φ := Φ) (β := β) (r := r) (some (threePoints i)) Q (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
    (o := 2 * PrimePowerApproximation.lowDigitSum sc 5) fun i => SieveParams.FilteredShiftedMono.filteredShifted_mono_radius (hLastBound i) hG₀
  have c2 := ControlledApprox.averagedStructuralData threePoints_injective admissiblePoint_threePoints (by norm_num) hLogHeightMulPos
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * roundingRadius h β r sc)) hControlledApprox
  have hTransferEstimate := LiftStackApprox.controlled_approx_lift_comap threePoints_injective (0, 1) t
    (max R₀ (Fintype.card (Φ × Fin (r + 1)) * roundingRadius h β r sc)) (splitByRowEquiv β r Φ Q) (TransferCertificate.uniform_fibers_equiv _)
    fun i => StructuralData.stack fun α => StructuralData.smul ((shiftedLevelCount β r : ℝ≥0)⁻¹)
      (GradedFlag.pushNodeFamily (fun _ : Unit × Fin (segmentDegree β r + 1) => Q) (some (threePoints i)) (2 * r : ℝ≥0)
        (GradedFlag.weightedStackFamily (Q := fun _ : Unit × Fin (segmentDegree β r + 1) => modulus7) (2 * r : ℝ≥0) fun b => vanishingFamily (α, b.2)))
  have hUniformApprox := ControlledApprox.comap2 (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv β r Φ Q))
    (averaged_stack_close threePoints_injective admissiblePoint_threePoints (by norm_num) hLogHeightMulPos
      (le_max_right R₀ (Fintype.card (Φ × Fin (r + 1)) * roundingRadius h β r sc)) _ hz)
  refine LiftStackApprox.controlled_approx_mono3
    (LiftStackApprox.controlled_trans c1 (LiftStackApprox.controlled_trans c2 (LiftStackApprox.controlled_trans hTransferEstimate hUniformApprox))) ?_
  obtain ⟨flagData, flagSpec, -, -, -, -⟩ := GradedFlag.Approximation15.error_level_chain_bounds hFourK
  have hLowDigitSumLe : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [GradedFlag.Approximation15.error_level_eq_rpow, GradedFlag.Approximation15.error_level_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvTLe : 1 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    rw [GradedFlag.Approximation15.error_level_eq_rpow, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLowDigitNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := by rw [GradedFlag.Approximation15.error_level_eq_rpow]; exact Real.rpow_nonneg (by linarith) _
  have hInvtLeInvT : 1 / (t : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le hTPos hTLeLogHeightMul
  set K := sc.T ^ (1 / 1000 : ℝ) with hKEq
  have hsq : Real.sqrt M ≤ K := by
    have hs0 := Real.sqrt_nonneg (M : ℝ)
    have hSqrtMSq := Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    nlinarith
  have hB : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ K := by
    have : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ M := by exact_mod_cast hProdCardLeM
    linarith
  have hB0 : (0 : ℝ) ≤ Fintype.card (Φ × Fin (r + 1)) := Nat.cast_nonneg _
  have hDigitLeK : PrimePowerApproximation.lowDigitSum sc 5 ≤ K * PrimePowerApproximation.lowDigitSum sc 5 := by
    have := mul_le_mul_of_nonneg_right hK1 hLowDigitNonneg
    linarith
  have hLowDigitMulSqrtMLe : PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 :=
    calc PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M ≤ PrimePowerApproximation.lowDigitSum sc 5 * K := mul_le_mul hLowDigitSumLe hsq (Real.sqrt_nonneg _) hLowDigitNonneg
      _ = K * PrimePowerApproximation.lowDigitSum sc 5 := mul_comm _ _
      _ ≤ PrimePowerApproximation.lowDigitSum sc 6 / 200 := flagData
  have hLowDigitMulCardLe : 2 * PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ 2 * (PrimePowerApproximation.lowDigitSum sc 6 / 200) := by
    have h1 : PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card (Φ × Fin (r + 1)) ≤ PrimePowerApproximation.lowDigitSum sc 5 * K := mul_le_mul_of_nonneg_left hB hLowDigitNonneg
    have h2 : PrimePowerApproximation.lowDigitSum sc 5 * K = K * PrimePowerApproximation.lowDigitSum sc 5 := mul_comm _ _
    have h3 : 2 * PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card (Φ × Fin (r + 1)) =
        2 * (PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have hDivtMulCardLe : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ 22 * (PrimePowerApproximation.lowDigitSum sc 6 / 200) := by
    have h1 : 1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤ PrimePowerApproximation.lowDigitSum sc 5 * K :=
      mul_le_mul (hInvtLeInvT.trans hInvTLe) hB hB0 hLowDigitNonneg
    have h2 : PrimePowerApproximation.lowDigitSum sc 5 * K = K * PrimePowerApproximation.lowDigitSum sc 5 := mul_comm _ _
    have h3 : 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) =
        22 * (1 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1))) := by ring
    rw [h3]
    linarith
  have hEightLowDigitLe : 4 * (2 * PrimePowerApproximation.lowDigitSum sc 5) ≤ 8 * (PrimePowerApproximation.lowDigitSum sc 6 / 200) := by linarith
  have hDivtSumLe : 4 / (t : ℝ) + 2 / (t : ℝ) ≤ 6 * (PrimePowerApproximation.lowDigitSum sc 6 / 200) := by
    have h3 : 4 / (t : ℝ) + 2 / (t : ℝ) = 6 * (1 / (t : ℝ)) := by ring
    rw [h3]
    linarith
  have hfin : 4 * (2 * PrimePowerApproximation.lowDigitSum sc 5) + (4 / (t : ℝ) + 2 / (t : ℝ)) + PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt M +
      2 * PrimePowerApproximation.lowDigitSum sc 5 * Fintype.card (Φ × Fin (r + 1)) + 22 / (t : ℝ) * Fintype.card (Φ × Fin (r + 1)) ≤
      PrimePowerApproximation.lowDigitSum sc 6 := by
    linarith
  refine le_trans (le_of_eq ?_) hfin
  ring

end ZetaTheory.SieveParams.averagedWeightProfile
