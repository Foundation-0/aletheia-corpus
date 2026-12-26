/- Reading edition
Shows that controlled approximation is stable under scalar multiplication and reweighting,
that saturation commutes with scaling, and assembles these facts into a filtered bound for
locally scaled families.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.S.ScaledFiltrationApproximation
public import P.Zeta.R.ReweightAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

private theorem gradedFamily_ext2 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem controlledApprox_smul2 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} {e : ℝ}
    (h : TransferCertificate.ControlledApprox y y' e) (c : ℝ≥0) : TransferCertificate.ControlledApprox (StructuralData.smul c y) (StructuralData.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem controlledApprox_reweight {w : ZeroEstimates.Setup2} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : StructuralData w Γ} {e : ℝ}
    (h : TransferCertificate.ControlledApprox y y' e) (c : ℝ≥0) (φ : Γ → Θ) : TransferCertificate.ControlledApprox (TransferCertificate.reweight c φ y) (TransferCertificate.reweight c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • partitionValue w.A.toEquivariantModel fun o => φ (X o))
    (y'.Y X ⊞₂ c • partitionValue w.A.toEquivariantModel fun o => φ (X o)) ≤ e
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem saturated_smul_comm {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → StructuralData w Γ) :
    TransferCertificate.averagedStructuralData hν pt t R (fun v => StructuralData.smul ρ (y v)) = StructuralData.smul ρ (TransferCertificate.averagedStructuralData hν pt (t * ρ) R y) := by
  apply gradedFamily_ext2
  funext X
  have hd : TransferCertificate.truncatedChartData hν t R (fun v => StructuralData.smul ρ (y v)) X = TransferCertificate.truncatedChartData hν (t * ρ) R y X := by
    simp only [TransferCertificate.truncatedChartData, StructuralData.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((TransferCertificate.truncatedChartData hν t R (fun v => StructuralData.smul ρ (y v)) X).supportFiltration.eval2
      ((pt.1 : ℚ), (pt.2 : ℚ))).center2
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((TransferCertificate.truncatedChartData hν (t * ρ) R y X).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem exists_filtered_bound_local_scaling : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : IntegralProjectivePoint → StructuralData w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (StructuralData.scaledPartitionFamily ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (TransferCertificate.cutOutInWeight (5 * ρ) (combineNodes ϖ R z)) (StructuralData.scaledPartitionFamily (5 * ρ)) (C * δ + PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaLeT ϖ R hOneLeVarpi hRLower hRLeGFourth Γ Δ _ _ act z ρ δ hz hδ hTLeVarpi o ho hInvTBound hzStep hFBound
  obtain ⟨R₀, hF⟩ := hFBound
  have hVarpiPos : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos hOneLeVarpi
  have hCert : TransferCertificate.admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i)))
      (StructuralData.smul (nodeWeight (nodeChoices i)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine TransferCertificate.le_mono_error2 (TransferCertificate.le_smul (hz (nodeChoices i)) (nodeWeight (nodeChoices i))) ?_
    have : (nodeWeight (nodeChoices i) : ℝ) ≤ 4 := by
      cases h : nodeChoices i <;> simp [nodeWeight]
      norm_num
    nlinarith
  have h2 := TransferCertificate.saturated_le_of_le three_injective (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) hVarpiPos (R := R) (R' := R₀) h1
    (fun i => hzStep (nodeChoices i)) (fun i => hF (nodeChoices i))
  have h3 : Le act (combineNodes ϖ R z) (StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R₀
      fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [combineNodes]
    convert TransferCertificate.le_smul h2 3 using 1
    push_cast
    ring
  have h4 : TransferCertificate.ControlledApprox (StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R₀
      fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)))
      (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have hTripleEq : (fun i : Fin 3 => StructuralData.smul (nodeWeight (nodeChoices i)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 0))
          = fun _ => (TransferCertificate.topPath : StructuralData w Δ) := by
        funext i
        apply gradedFamily_ext2
        funext X
        show nodeWeight (nodeChoices i) • (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X = (0 : w.A.M.F)
        rw [MetricCone.zero_smul2, MetricCone.smul_zero2]
      have hScaledZeroEq : StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * 0) = StructuralData.smul 3 (TransferCertificate.topPath : StructuralData w Δ) := by
        apply gradedFamily_ext2
        funext X
        show (10 * 0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, MetricCone.zero_smul2, MetricCone.smul_zero2]
      rw [hTripleEq, hScaledZeroEq]
      have hTopPathShift : TransferCertificate.HasUniformBoundedApproximation (TransferCertificate.topPath : StructuralData w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (nodeChoices 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [MetricCone.zero_smul2, dist_self]
        exact ho
      have hc := TransferCertificate.averaged_const_close three_injective hCert (by norm_num) hVarpiPos (R := R₀) (TransferCertificate.topPath : StructuralData w Δ) hTopPathShift
      refine ZetaTheory.BlockIndex3.ReweightAlgebra.controlledApprox_mono (controlledApprox_smul2 hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have hRhoNe : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => StructuralData.smul (nodeWeight (nodeChoices i)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ))
          = fun i => StructuralData.smul ρ (TransferCertificate.reweight (n i : ℝ≥0) id (TransferCertificate.topPath : StructuralData w Δ)) := by
        funext i
        apply gradedFamily_ext2
        funext X
        show nodeWeight (nodeChoices i) • ρ • partitionValue w.A.toEquivariantModel X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => id (X o))
        rw [MetricCone.zero_box, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, nodeWeight, nodeChoices, mul_comm]
      rw [el, saturated_smul_comm three_injective (1, 0) ϖ R₀ hRhoNe]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos hVarpiPos hρ
      have hVarpiPos2 : (0 : ℝ) < ϖ := hVarpiPos
      have hz : TransferCertificate.HasUniformBoundedApproximation (TransferCertificate.topPath : StructuralData w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (nodeChoices 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [MetricCone.zero_smul2, dist_self]
        positivity
      have hPathsShift : ∀ v, TransferCertificate.HasUniformBoundedApproximation (TransferCertificate.reweight (n v : ℝ≥0) id (TransferCertificate.topPath : StructuralData w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (nodeChoices v) X hX
        have hYEq9 : (TransferCertificate.reweight (n v : ℝ≥0) id (TransferCertificate.topPath : StructuralData w Δ)).Y X
            = ρ⁻¹ • (StructuralData.smul (nodeWeight (nodeChoices v)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : StructuralData w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ hRhoNe, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [hYEq9, MetricCone.dist_smul_smul]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have hOneShift : TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (nodeChoices 0) X hX
        have hYEq9 : (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (StructuralData.smul (nodeWeight (nodeChoices 0)) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X = (4 * ρ)⁻¹ • nodeWeight (nodeChoices 0) • ρ • partitionValue w.A.toEquivariantModel X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [nodeChoices, nodeWeight, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [hYEq9, MetricCone.dist_smul_smul]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := GradedFlag.scaled_gradedFamily_estimate three_injective hCert (by norm_num) ht n (fun _ => (TransferCertificate.topPath : StructuralData w Δ))
        (fun _ => hz) hPathsShift hOneShift
      have hC := TransferCertificate.averaged_const_close three_injective hCert (by norm_num) ht (R := R₀) (TransferCertificate.topPath : StructuralData w Δ) hz
      have hD := controlledApprox_reweight hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := ZetaTheory.BlockIndex3.ReweightAlgebra.controlled_trans hB hD
      have hG := controlledApprox_smul2 (controlledApprox_smul2 hE ρ) 3
      have hScaledSum : StructuralData.smul 3 (StructuralData.smul ρ (TransferCertificate.reweight (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (TransferCertificate.topPath : StructuralData w Δ)))
          = StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * ρ) := by
        apply gradedFamily_ext2
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • partitionValue w.A.toEquivariantModel fun o => id (X o))
          = (10 * ρ) • partitionValue w.A.toEquivariantModel X
        rw [MetricCone.zero_box, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [hScaledSum] at hG
      refine ZetaTheory.BlockIndex3.ReweightAlgebra.controlledApprox_mono hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have hRhoMulLe : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [hRhoMulLe, e2]
      nlinarith
  have h5 := TransferCertificate.le_of_close_right h3 h4
  have hShiftFive := TransferCertificate.le_smoothing h5 (5 * ρ)
  have h7 : TransferCertificate.ControlledApprox (TransferCertificate.cutOutInWeight (5 * ρ) (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * ρ)))
      (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := ZetaTheory.Filter.CutOutApprox.controlledApprox_const_add_zero (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 0) 0
      have hLocalEq5 : StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * 0) =
          TransferCertificate.add (StructuralData.smul 0 (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 0)) (StructuralData.scaledPartitionFamily 0) := by
        apply gradedFamily_ext2
        funext X
        show (10 * 0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X = (0 : ℝ≥0) • (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X ⊞₂ (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X
        simp
      have expansionSize : StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (5 * 0) = StructuralData.smul 0 (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) 0) := by
        apply gradedFamily_ext2
        funext X
        show (5 * 0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X = (0 : ℝ≥0) • (0 : ℝ≥0) • partitionValue w.A.toEquivariantModel X
        simp
      rw [hLocalEq5, expansionSize, mul_zero]
      exact key
    · have key := ZetaTheory.BlockIndex3.ReweightAlgebra.cut_reweight_controlled (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (TransferCertificate.topPath : StructuralData w Δ)
      have hLocalEq5 : StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (10 * ρ) = TransferCertificate.reweight (10 * ρ) id (TransferCertificate.topPath : StructuralData w Δ) := by
        apply gradedFamily_ext2
        funext X
        show (10 * ρ) • partitionValue w.A.toEquivariantModel X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • partitionValue w.A.toEquivariantModel (fun o => id (X o))
        simp
      have expansionSize : StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (5 * ρ) = TransferCertificate.reweight (10 * ρ - 5 * ρ) id (TransferCertificate.topPath : StructuralData w Δ) := by
        apply gradedFamily_ext2
        funext X
        show (5 * ρ) • partitionValue w.A.toEquivariantModel X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • partitionValue w.A.toEquivariantModel (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [hLocalEq5, expansionSize]
      exact key
  have hSqLe19 := TransferCertificate.le_of_close_right hShiftFive h7
  refine TransferCertificate.le_mono_error2 hSqLe19 ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hScaleBound.prime_power_scale_of_bounds.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have hSqLe19 : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have hPowTenLe : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hTPos.le]
    exact hSqLe19.trans (hPowTenLe.trans hT)
  have hRpowLe : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have key : 9160 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [div_le_iff₀ hTPos, ← Real.rpow_add_one hTPos.ne']
    linarith
  have hOLeInvT : o ≤ 1 / sc.T := by rw [le_div_iff₀ hTPos]; linarith
  have hInvVarpiLe : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le hTPos hTLeVarpi
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have hDivEq : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, hDivEq]
  rw [e1] at key
  push_cast
  linarith

variable {w : ZeroEstimates.Setup2}

theorem le_local_mono {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (StructuralData.scaledPartitionFamily (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (StructuralData.scaledPartitionFamily (Γ := Δ) ρ') δ := by
  have h2 := TransferCertificate.le_add_right2 h (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) (ρ' - ρ))
  have he : TransferCertificate.add (StructuralData.scaledPartitionFamily (w := w) (Γ := Δ) ρ) (StructuralData.scaledPartitionFamily (ρ' - ρ)) = StructuralData.scaledPartitionFamily ρ' := by
    apply gradedFamily_ext2
    funext X
    show ρ • partitionValue w.A.toEquivariantModel X ⊞₂ (ρ' - ρ) • partitionValue w.A.toEquivariantModel X = ρ' • partitionValue w.A.toEquivariantModel X
    rw [MetricCone.smul_box_smul_same, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end ZetaTheory.Filter
