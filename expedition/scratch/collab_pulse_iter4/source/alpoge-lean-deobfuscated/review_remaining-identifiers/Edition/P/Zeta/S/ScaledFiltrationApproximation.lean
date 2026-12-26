/- Reading edition
Establishes truncation and distance bounds for scaled filtrations, proves centering
commutes with box addition when the second term has zero first moment, and states a scaled
approximation estimate for graded families.
-/

module

public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.P.PartitionCellDecomposition
import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationJointMeasureMoments
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.C.ConvolutionDefectGridSums
import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ScaledFiltrationApprox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem truncate_smul_eq_of_bounded_div {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R A : ℕ} (hA : R ≤ A)
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (A : ℝ≥0) = t • u := by
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  have hRA : (R : ℝ) ≤ A := by exact_mod_cast hA
  obtain ⟨h1, h2⟩ := hu
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_truncate, Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ hScalarCondition, neg_mul, div_mul_cancel₀ _ hScalarCondition.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hScalarCondition

theorem dist_graded_approx_smul_le {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u y ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • y)) (t • y) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have hDistNormalizeTruncLeOne : dist ((t • y).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • y)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • y).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncate_smul_eq_of_bounded_div ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h4 := dist_triangle4 (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0)) (t • u) (t • y)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0)), dist_comm (t • u) (t • y)]

theorem centered_boxAdd_of_firstMoment_zero {x y : w.A.M.F} (hy : y.mean2 = 0) : (x ⊞₂ y).center2 = x.center2 ⊞₂ y := by
  unfold Filtration2.center2
  rw [Filtration2.box_translate_left, Filtration2.degree_box, hy, add_zero]

end ZetaTheory.ScaledFiltrationApprox

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ScaledFiltrationApprox

variable {w : ZeroEstimates.Setup2}

variable {Γ : Type} [Fintype Γ] {k : ℕ}

theorem scaled_gradedFamily_estimate {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt)
    (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R₀ : ℕ} (ρ : Fin k → ℕ) (z : Fin k → StructuralData w Γ) {o : ℝ}
    (hz : ∀ v, HasUniformBoundedApproximation (z v) (R / t) o) (hScaledFiltered : ∀ v, HasUniformBoundedApproximation (reweight (ρ v : ℝ≥0) id (z v)) (R / t) o)
    (hF : HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := Γ) 1) (R₀ / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R fun v => reweight (ρ v : ℝ≥0) id (z v))
      (reweight (((∑ v, ρ v : ℕ) : ℝ≥0) / k) id (averagedStructuralData hν pt t R z))
      (10 * (1 + ∑ v, (ρ v : ℝ)) * o + 100 * (1 + ∑ v, (ρ v : ℝ)) / t) := by
  classical
  intro X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hKTPos : (0 : ℝ) < k * t := mul_pos hkPos hScalarCondition
  set F : w.A.M.F := partitionValue w.A.toEquivariantModel X with hFEq5
  set S : ℝ := ∑ v, (ρ v : ℝ) with hSEq3
  set DerivativeStableCoordinates : ℝ≥0 := ((∑ v, ρ v : ℕ) : ℝ≥0) with hCardDef
  have hS : 0 ≤ S := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have hSn : (DerivativeStableCoordinates : ℝ) = S := by rw [hCardDef, hSEq3]; push_cast; rfl
  have hρ : ∀ v, ((ρ v : ℝ≥0) : ℝ) = (ρ v : ℝ) := fun v => NNReal.coe_natCast _
  choose u hu hud using fun v => hz v X hX
  choose u' hu' hUPrimeEq using fun v => hScaledFiltered v X hX
  obtain ⟨u₀, hUZeroSpec, hu0Spec⟩ := hF X hX
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hYEqF : (StructuralData.scaledPartitionFamily (w := w) (Γ := Γ) 1).Y X = F := by
    rw [show (StructuralData.scaledPartitionFamily (w := w) (Γ := Γ) 1).Y X = (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X from rfl, one_smul]
  have hYShiftEq : ∀ v, (reweight (ρ v : ℝ≥0) id (z v)).Y X = (z v).Y X ⊞₂ (ρ v : ℝ≥0) • F := fun v => rfl
  have hFFirstMomentZero : F.mean2 = 0 := by
    have h := StructuralData.scaledPartition_mean_zero (w := w) (Γ := Γ) 1 X hX
    rwa [one_smul] at h
  have hDistNormalizeSmulFLe : dist (LocalModels.normalizeTrunc R₀ (t • F)) (t • F) ≤ 2 * (t * o) + 1 := by
    have h := dist_graded_approx_smul_le ht hUZeroSpec hu0Spec
    rwa [hYEqF] at h
  obtain ⟨c, hcz, hCSpec⟩ := ZetaTheory.PartitionCellDecomposition.exists_cellDecomposition_cancels (w := w) X hX ht R₀
  obtain ⟨D, hD⟩ : ∃ D, D = truncatedChartData hν t R z X := ⟨_, rfl⟩
  obtain ⟨D'', hDSecondDef⟩ : ∃ D, D = truncatedChartData hν t R (fun v => reweight (ρ v : ℝ≥0) id (z v)) X := ⟨_, rfl⟩
  have hDZEq : ∀ v, D.z v = LocalModels.normalizeTrunc R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hZEq2 : ∀ v, D''.z v = LocalModels.normalizeTrunc R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) := fun v => by
    rw [hDSecondDef]; rfl
  have hDGEqual : D''.g = D.g := by rw [hD, hDSecondDef]; rfl
  have hint : ∀ v, LocalModels.IsIntegerStep (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) (D.R v + ρ v * c.R) := by
    intro v
    have h1 := (grid_bounded_one_iff_integer_step).2 (D.int v)
    have h2 := (grid_bounded_one_iff_integer_step).2 (c.int.smul (ρ v))
    have h3 := GridBounded.box one_pos h1 h2
    rw [← Nat.cast_add] at h3
    exact (grid_bounded_one_iff_integer_step).1 h3
  let D' : LocalModels.Data2 w.A.M k :=
    { D with z := fun v => D.z v ⊞₂ (ρ v : ℝ≥0) • c.z, R := fun v => D.R v + ρ v * c.R, int := hint }
  have hZCompatible : ∀ v, Filtration2.CancelsOnSteps c.z c.z' (D.z v) := fun v => by
    rw [hDZEq]; exact hCSpec _ ((z v).fix X hX) R
  have hDistZSecondFirstLe : ∀ v, dist (D''.z v) (D'.z v) ≤ (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by
    intro v
    have e1 := dist_graded_approx_smul_le ht (hu' v) (hUPrimeEq v)
    have e2 := dist_graded_approx_smul_le ht (hu v) (hud v)
    rw [hYShiftEq v] at e1
    have hs : t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F) = t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F) := by
      rw [AuxiliaryTheory.MetricCone.smul_box, smul_smul, smul_smul, mul_comm]
    have hDistSmulBoxZLe : dist (t • (z v).Y X ⊞₂ (ρ v : ℝ≥0) • (t • F)) (D'.z v) ≤
        (2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1) := by
      show dist _ (D.z v ⊞₂ (ρ v : ℝ≥0) • c.z) ≤ _
      rw [hDZEq, hcz]
      refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add ?_ ?_)
      · rw [dist_comm]; exact e2
      · rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm, hρ]
        exact mul_le_mul_of_nonneg_left hDistNormalizeSmulFLe (Nat.cast_nonneg _)
    rw [hZEq2]
    calc _ ≤ dist (LocalModels.normalizeTrunc R (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F))) (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) +
          dist (t • ((z v).Y X ⊞₂ (ρ v : ℝ≥0) • F)) (D'.z v) := dist_triangle _ _ _
      _ ≤ (2 * (t * o) + 1) + ((2 * (t * o) + 1) + (ρ v : ℝ) * (2 * (t * o) + 1)) :=
          add_le_add e1 (by rw [hs]; exact hDistSmulBoxZLe)
      _ = (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := by ring
  have hsum : ∑ v, dist (D''.z v) (D'.z v) ≤ (2 * k + S) * (2 * (t * o) + 1) := by
    calc _ ≤ ∑ v, (2 + (ρ v : ℝ)) * (2 * (t * o) + 1) := Finset.sum_le_sum fun v _ => hDistZSecondFirstLe v
      _ = (2 * k + S) * (2 * (t * o) + 1) := by
        rw [← Finset.sum_mul, Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  obtain ⟨hgcd, -⟩ := hCoeffBound15
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hgcd
    norm_num at hgcd
  have hFiberDistEstimate := LocalModels.dist_supportFiltration_eval_le D'' D' hDGEqual _ hPtNeZero
  have hFiberBoxEstimate := LocalModels.support_genericFiber_box_sum c D D' rfl hZCompatible ρ (fun v => rfl) _ hPtNeZero
  have hA : dist (D''.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ DerivativeStableCoordinates • (t • F)) ≤
      (2 * k + 2 * S) * (2 * (t * o) + 1) := by
    have e2 : dist (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ DerivativeStableCoordinates • (t • F)) ≤
        S * (2 * (t * o) + 1) := by
      rw [hFiberBoxEstimate]
      refine (AuxiliaryTheory.MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, zero_add, AuxiliaryTheory.MetricCone.dist_smul_smul, hcz, hSn]
      exact mul_le_mul_of_nonneg_left hDistNormalizeSmulFLe hS
    have hFiberDistTriangle := dist_triangle (D''.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
      (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂ DerivativeStableCoordinates • (t • F))
    nlinarith [hFiberDistEstimate.trans hsum]
  have hScaledFFirstMomentZero : (DerivativeStableCoordinates • (t • F)).mean2 = 0 := by rw [Filtration2.degree_smul, Filtration2.degree_smul, hFFirstMomentZero, mul_zero, mul_zero]
  have hDivKSmulEq : (DerivativeStableCoordinates / k) • F = ((k : ℝ≥0) * t)⁻¹ • (DerivativeStableCoordinates • (t • F)) := by
    rw [smul_smul, smul_smul]
    congr 1
    have htNeZero : (t : ℝ≥0) ≠ 0 := ht.ne'
    have hkNeZero : (k : ℝ≥0) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
  have hL : (averagedStructuralData hν pt t R fun v => reweight (ρ v : ℝ≥0) id (z v)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D''.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 := by rw [hDSecondDef]; rfl
  have hR : (reweight (DerivativeStableCoordinates / k) id (averagedStructuralData hν pt t R z)).Y X =
      ((k : ℝ≥0) * t)⁻¹ • (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 ⊞₂ (DerivativeStableCoordinates / k) • F := by rw [hD]; rfl
  rw [hL, hR, hDivKSmulEq, ← AuxiliaryTheory.MetricCone.smul_box, ← centered_boxAdd_of_firstMoment_zero hScaledFFirstMomentZero, AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hξ : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  rw [hξ]
  have key : ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) ≤
      10 * (1 + S) * o + 100 * (1 + S) / t := by
    rw [inv_mul_le_iff₀ hKTPos]
    have hx : (k : ℝ) * t * (10 * (1 + S) * o + 100 * (1 + S) / t) =
        10 * k * t * (1 + S) * o + 100 * k * (1 + S) := by field_simp
    rw [hx]
    have hTONonneg : 0 ≤ (t : ℝ) * o := mul_nonneg hScalarCondition.le ho
    have hSTONonneg : 0 ≤ S * ((t : ℝ) * o) := mul_nonneg hS hTONonneg
    nlinarith [mul_nonneg (sub_nonneg.2 hOneLeK) hSTONonneg, mul_nonneg (sub_nonneg.2 hOneLeK) hTONonneg,
      mul_nonneg (sub_nonneg.2 hOneLeK) hS, mul_nonneg hkPos.le hTONonneg]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * ((2 * k + 2 * S) * (2 * (t * o) + 1)) :=
        mul_le_mul_of_nonneg_left ((Filtration2.dist_truncation_le hm _ _).trans hA) (inv_nonneg.2 hKTPos.le)
    _ ≤ _ := key

end ZetaTheory.GradedFlag
