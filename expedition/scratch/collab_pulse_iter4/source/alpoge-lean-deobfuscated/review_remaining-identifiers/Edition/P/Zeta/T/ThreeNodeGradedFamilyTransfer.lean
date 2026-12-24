/- Reading edition
Combines truncation, generic fiber, and defect estimates to control the approximation
parameters and norm of a graded family constructed from three weighted nodes.
-/

module

public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.P.PathApproximationStability
import P.Zeta.I.IntegerLiftConstruction
import P.Zeta.D.DyadicFiberDegreeBound
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
import P.Auxiliary.S.SymmetricPowerGenericFiber
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.C.ChartFiberPointProperties
import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.ThreeNodeTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private theorem norm_generic_fiber_le_sum_norm {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ ∑ v, norm2 (D.z v) := by
  let D' : LocalModels.Data2 A.M k :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero }
  have hRadiusZero : D'.degree2 = 0 := by simp [LocalModels.Data2.degree2, D']
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hCenteredNormBound2 : norm2 (D'.supportFiltration.eval2 p).center2 ≤ 0 := by
    have h := IntegralEvaluation.norm_truncation_le (D'.supportFiltration_eval_boundedBy hp)
    rwa [hRadiusZero, Nat.cast_zero] at h
  have hFiberMeanZero : (D'.supportFiltration.eval2 p).mean2 = 0 := by
    rw [D'.supportFiltration_degree_eq_sum hp]
    simp [D', Filtration2.first_moment_eq_zero2]
  have hsq := Filtration2.normOf_truncation_sq hm (D'.supportFiltration.eval2 p)
  have h0 : norm2 (D'.supportFiltration.eval2 p) = 0 := by
    have hc0 : norm2 (D'.supportFiltration.eval2 p).center2 = 0 := le_antisymm hCenteredNormBound2 (normOf_nonneg _)
    rw [hc0, hFiberMeanZero] at hsq
    have h2 : norm2 (D'.supportFiltration.eval2 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := LocalModels.dist_supportFiltration_eval_le D D' rfl p hp
  calc norm2 (D.supportFiltration.eval2 p) ≤ dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) + norm2 (D'.supportFiltration.eval2 p) := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm2 (D.z v) := rfl

private theorem truncate_smul_of_bounded_div {w : ZeroEstimates.Setup2} {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hTPos : (0 : ℝ) < t := by exact_mod_cast ht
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
    rw [div_le_iff₀ hTPos, neg_mul, div_mul_cancel₀ _ hTPos.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) hTPos

private theorem dist_normalize_trunc_smul_le {w : ZeroEstimates.Setup2} {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u x ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have hDistLeOne : dist ((t • x).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • x)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • x).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [truncate_smul_of_bounded_div ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

private theorem is_bounded_by_mono {w : ZeroEstimates.Setup2} {u : w.A.M.F} {R R' : ℝ} (hu : IsBoundedBy u R) (h : R ≤ R') :
    IsBoundedBy u R' := by
  obtain ⟨h1, h2⟩ := hu
  refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt h ha)⟩
  rw [← h1]
  exact u.anti (by linarith)

private theorem node_weight_bounds (v : IntegralProjectivePoint) : (3 : ℝ) ≤ nodeWeight v ∧ (nodeWeight v : ℝ) ≤ 4 := by
  cases v <;> norm_num [nodeWeight]

private theorem three_point_condition_one_zero : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := by
  refine ⟨by norm_num, fun v => ?_⟩
  fin_cases v <;> simp

private theorem div_three_mul_le_of_log_bounds {C₀ ϖ weightedSum4 logTerm M L modulus5 normDefect degreeSum2 quadraticError : ℝ} (hϖ : 1 ≤ ϖ) (hL : 0 ≤ L)
    (hSqrtNNonneg : 0 ≤ quadraticError) (hLogProductEq : modulus5 * Real.log (6 * modulus5) = L * ϖ) (hDegreeSumLe2 : degreeSum2 ≤ ϖ * weightedSum4 + 3 * ϖ * logTerm)
    (hSizeLe : quadraticError ≤ 75 * ϖ ^ 2 * M ^ 2)
    (hDF : normDefect ≤ degreeSum2 + C₀ * 3 * Real.log (2 * 2) * quadraticError + C₀ * 3 * modulus5 * Real.log (2 * 3 * modulus5)) :
    normDefect / (3 * ϖ) ≤ weightedSum4 / 3 + logTerm + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L := by
  have hVarpiPos : 0 < ϖ := by linarith
  have hAbsCNonneg : 0 ≤ |C₀| := abs_nonneg C₀
  have hLogFourLe : Real.log (2 * 2) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * 2 by norm_num)
    linarith
  have hLogFourNonneg : 0 ≤ Real.log (2 * 2) := Real.log_nonneg (by norm_num)
  have hLogTermLe : C₀ * 3 * Real.log (2 * 2) * quadraticError ≤ |C₀| * 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
    have h1 : C₀ * (3 * Real.log (2 * 2) * quadraticError) ≤ |C₀| * (3 * Real.log (2 * 2) * quadraticError) :=
      mul_le_mul_of_nonneg_right (le_abs_self C₀) (by positivity)
    have h2 : 3 * Real.log (2 * 2) * quadraticError ≤ 3 * 3 * (75 * ϖ ^ 2 * M ^ 2) := by
      have h3 : Real.log (2 * 2) * quadraticError ≤ 3 * (75 * ϖ ^ 2 * M ^ 2) :=
        mul_le_mul hLogFourLe hSizeLe hSqrtNNonneg (by norm_num)
      linarith
    have h4 : |C₀| * (3 * Real.log (2 * 2) * quadraticError) ≤ |C₀| * (3 * 3 * (75 * ϖ ^ 2 * M ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 hAbsCNonneg
    linarith
  have hLogSix : Real.log (2 * 3 * modulus5) = Real.log (6 * modulus5) := by norm_num
  have hPolyTermLe : C₀ * 3 * modulus5 * Real.log (2 * 3 * modulus5) ≤ |C₀| * 3 * (L * ϖ) := by
    rw [hLogSix, mul_assoc, hLogProductEq]
    have : 0 ≤ 3 * (L * ϖ) := by positivity
    calc C₀ * 3 * (L * ϖ) = C₀ * (3 * (L * ϖ)) := by ring
      _ ≤ |C₀| * (3 * (L * ϖ)) := mul_le_mul_of_nonneg_right (le_abs_self C₀) this
      _ = |C₀| * 3 * (L * ϖ) := by ring
  rw [div_le_iff₀ (by positivity)]
  linarith

private theorem combine_transfer_error_bounds {C₀ ϖ scaleRatio error δ weightedSum4 logTerm M L Dc : ℝ} (hϖ : 1 ≤ ϖ) (hCoreSidesNonneg : 0 ≤ error) (hδ : 0 ≤ δ)
    (hsC : 0 ≤ weightedSum4) (hLogTermNonneg2 : 0 ≤ logTerm) (hL : 0 ≤ L) (hM : 0 ≤ ϖ * M ^ 2)
    (hDcLe : Dc ≤ weightedSum4 / 3 + logTerm + |C₀| * 225 * (ϖ * M ^ 2) + |C₀| * L) :
    3 * (scaleRatio + (4 * error + δ) + 5 / ϖ) + δ ≤ 3 * scaleRatio + (700 * |C₀| + 100) * (error + δ + 1 / ϖ) ∧
    3 * Dc + logTerm ≤ weightedSum4 + (700 * |C₀| + 100) * (ϖ * M ^ 2 + L + logTerm) ∧
    3 * ((4 * error + δ) + 10 / ϖ) + δ ≤ (700 * |C₀| + 100) * (error + δ + 1 / ϖ) ∧
    Dc ≤ (700 * |C₀| + 100) * (weightedSum4 + ϖ * M ^ 2 + L + logTerm) := by
  have hAbsCNonneg : 0 ≤ |C₀| := abs_nonneg C₀
  have hu : 0 ≤ 1 / ϖ := by positivity
  have h5 : 5 / ϖ = 5 * (1 / ϖ) := by ring
  have hTenDiv : 10 / ϖ = 10 * (1 / ϖ) := by ring
  have hp1 : 0 ≤ |C₀| * (error + δ + 1 / ϖ) := by positivity
  have hp2 : 0 ≤ |C₀| * (ϖ * M ^ 2) := mul_nonneg hAbsCNonneg hM
  have hp3 : 0 ≤ |C₀| * L := mul_nonneg hAbsCNonneg hL
  have hC0MulNonneg : 0 ≤ |C₀| * logTerm := mul_nonneg hAbsCNonneg hLogTermNonneg2
  have hC0MulSNonneg : 0 ≤ |C₀| * weightedSum4 := mul_nonneg hAbsCNonneg hsC
  rw [h5, hTenDiv]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

private theorem exists_three_point_fiber_defect_bound : ∃ C₀ : ℝ, ∀ (w : ZeroEstimates.Setup2) (vectors : Fin 3 → w.A.M.F) (modulus5 : ℕ)
    (hz : ∀ v, LocalModels.IsIntegerStep (vectors v) modulus5), (∀ v, w.A.isFiniteBasic (vectors v)) → 1 ≤ modulus5 →
    w.d.D ((TransferCertificate.chartData three_injective vectors modulus5 hz).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) ≤
      ∑ v, w.d.D (vectors v) + C₀ * 3 * Real.log (2 * 2) * ∑ v, norm2 (vectors v) ^ 2 +
        C₀ * 3 * modulus5 * Real.log (2 * 3 * modulus5) := by
  obtain ⟨C₀, hC₀⟩ := ZetaTheory.Probabilistic.NodeDegreeBounds.degree_fiber_bound
  refine ⟨C₀, fun w vectors modulus5 hz hfin hOneLeSize4 => ?_⟩
  have hChartG : ∀ v : Fin 3, (TransferCertificate.chartData three_injective vectors modulus5 hz).g v =
      intMatrixCast ℚ (ZetaTheory.Probabilistic.shear6 ((![0, 1, 2] : Fin 3 → ℤ) v)) := fun v => rfl
  have hDetOne : ∀ v : Fin 3, (ZetaTheory.Probabilistic.shear6 ((![0, 1, 2] : Fin 3 → ℤ) v)).det = 1 := fun v => by
    simp [ZetaTheory.Probabilistic.shear6, Matrix.det_fin_two]
  have hHeightLe : ∀ v : Fin 3, matrixHeight (ZetaTheory.Probabilistic.shear6 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold matrixHeight
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, l⟩ := q
    fin_cases v <;> fin_cases i <;> fin_cases l <;> simp [ZetaTheory.Probabilistic.shear6]
  let E : ArithmeticModel.IntegralSupportData w.A 3 := ArithmeticModel.IntegralSupportData.mk (TransferCertificate.chartData three_injective vectors modulus5 hz)
    (fun v => ZetaTheory.Probabilistic.shear6 ((![0, 1, 2] : Fin 3 → ℤ) v)) hChartG hDetOne hfin 2 hHeightLe
  have hsone := hC₀ w.A w.d 3 E ![0, 1, 2] 2 modulus5 (by norm_num) three_injective (by norm_num)
    (fun v => by fin_cases v <;> simp) (fun v => rfl) (fun v => rfl) hOneLeSize4
  have hoff : (TransferCertificate.chartData three_injective vectors modulus5 hz).IsAdapted ((1 : ℚ), (0 : ℚ)) := by
    refine ⟨by simp, fun v => ?_⟩
    rw [LocalModels.Data2.ratio_scalar_descends, hChartG]
    fin_cases v <;> simp [ZetaTheory.Probabilistic.shear6]
  have hFiberEq : (TransferCertificate.chartData three_injective vectors modulus5 hz).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = E.eval2 (1, 0) := by
    rw [show (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) = ((1 : ℚ), (0 : ℚ)) by simp]
    exact LocalModels.Data2.supportFiltration_eval_of_adapted _ hoff
  rw [hFiberEq]
  push_cast at hsone
  exact hsone

private theorem scaled_three_point_transfer_norm_le {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] (ϖ : ℝ≥0) (hϖ : 1 ≤ ϖ) (modulus5 : ℕ)
    (y : Fin 3 → StructuralData w Γ) (X₀ : SampleDomain → Γ) (hXZero2 : Uniform2 X₀) {R o b : ℝ} (D : Fin 3 → ℝ)
    (hy : ∀ v, HasUniformPathApproximation (y v) R (D v) o) (hR : R ≤ modulus5 / ϖ) (hb : ∀ v, norm2 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ b) :
    norm2 ((StructuralData.smul 3 (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ modulus5 y)).Y X₀) ≤ 3 * (2 * (ϖ * o) + 1 + b) / ϖ := by
  have hOneLeVarpi : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hVarpiPosNN : (0 : ℝ≥0) < ϖ := by exact_mod_cast hVarpiPos
  show norm2 ((3 : ℝ≥0) • TransferCertificate.averagedFiberValue three_injective (1, 0) ϖ modulus5 y X₀) ≤ _
  unfold TransferCertificate.averagedFiberValue
  rw [normOf_smul, normOf_smul]
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hp : (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)) ≠ 0 := by simp
  have hCenteredNormBound2 := Filtration2.normOf_truncation_sq hm ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ)))
  have hCenteredNormLe : norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).center2 ≤
      norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))) := by
    refine (pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 ?_
    nlinarith [sq_nonneg ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).mean2]
  have hG := norm_generic_fiber_le_sum_norm (TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀) hp
  have hNormBound : ∀ v, norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).z v) ≤ 2 * (ϖ * o) + 1 + b := by
    intro v
    show norm2 (LocalModels.normalizeTrunc modulus5 ((ϖ : ℝ≥0) • (y v).Y X₀)) ≤ _
    obtain ⟨u, hu, hud⟩ := hy v X₀ hXZero2
    have hd := dist_normalize_trunc_smul_le hVarpiPosNN (is_bounded_by_mono hu.range hR) hud
    have h1 := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm (LocalModels.normalizeTrunc modulus5 ((ϖ : ℝ≥0) • (y v).Y X₀)) ((ϖ : ℝ≥0) • (y v).Y X₀)
    linarith [hb v]
  rw [Fin.sum_univ_three] at hG
  have hsum := add_le_add (add_le_add (hNormBound 0) (hNormBound 1)) (hNormBound 2)
  have key : norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 (((1 : ℤ) : ℚ), ((0 : ℤ) : ℚ))).center2 ≤
      3 * (2 * (ϖ * o) + 1 + b) := by linarith
  simp only [Int.cast_one, Int.cast_zero] at key
  push_cast
  rw [le_div_iff₀ hVarpiPos]
  have e : (3 : ℝ) * ((3 * (ϖ : ℝ))⁻¹ *
      norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 ((1 : ℚ), (0 : ℚ))).center2) * ϖ =
      norm2 ((TransferCertificate.truncatedChartData three_injective ϖ modulus5 y X₀).supportFiltration.eval2 ((1 : ℚ), (0 : ℚ))).center2 := by
    field_simp
  rw [e]
  exact key

private theorem transfer_norm_expression_le {C₀ ϖ ν error δ : ℝ} (hϖ : 1 ≤ ϖ) (hν : 0 ≤ ν) (hCoreSidesNonneg : 0 ≤ error)
    (hδ1 : δ ≤ 1) : 3 * (2 * (ϖ * (4 * error + δ)) + 1 + 4 * ϖ * ν) / ϖ ≤ (700 * |C₀| + 100) * (ν + error + 1) := by
  have hVarpiPos : 0 < ϖ := by linarith
  have hAbsCNonneg : 0 ≤ |C₀| := abs_nonneg C₀
  rw [div_le_iff₀ hVarpiPos]
  have h1 : 0 ≤ |C₀| * (ν + error + 1) * ϖ := by positivity
  have h2 : ϖ * δ ≤ ϖ := by nlinarith
  nlinarith [mul_nonneg hVarpiPos.le hν, mul_nonneg hVarpiPos.le hCoreSidesNonneg]

theorem exists_three_node_transfer_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : ZeroEstimates.Setup2) {Γ : Type} [Fintype Γ] {S S₁ δ : ℝ}, ApproxRegime S S₁ δ →
    ∀ (ϖ : ℝ≥0), 1 ≤ ϖ → ∀ (modulus5 : ℕ) (z : IntegralProjectivePoint → StructuralData w Γ) (heightZ2 : IntegralProjectivePoint → ℝ) {scaledSize error ν : ℝ},
    0 ≤ scaledSize → 0 ≤ error → 0 ≤ ν → (∀ i, 0 ≤ heightZ2 (nodeChoices i)) →
    (∀ i, HasUniformPathApproximation (z (nodeChoices i)) scaledSize (heightZ2 (nodeChoices i)) error) → (∀ i, familyNorm (z (nodeChoices i)) ≤ ν) →
    (ϖ : ℝ) * (4 * scaledSize + 4 * error + 2) + 4 ≤ modulus5 → (modulus5 : ℝ) / ϖ + 4 * scaledSize + 4 * error + 10 ≤ S₁ →
    C * (∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) + ϖ * (ν + error + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ +
      S₁ ^ 6 * Real.log S) ≤ S / 10 ^ 9 →
    HasUniformPathApproximation (combineNodes ϖ modulus5 z) (3 * (modulus5 / ϖ) + C * (error + δ + 1 / ϖ))
            (∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) +
              C * (ϖ * (ν + error + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ + S₁ ^ 6 * Real.log S))
            (C * (error + δ + 1 / ϖ)) ∧
      familyNorm (combineNodes ϖ modulus5 z) ≤ C * (ν + error + 1) := by
  obtain ⟨C₀, hC₀⟩ := exists_three_point_fiber_defect_bound
  refine ⟨700 * |C₀| + 100, by linarith [abs_nonneg C₀], ?_⟩
  intro w Γ _ S S₁ δ hr ϖ hϖ modulus5 z heightZ2 scaledSize error ν hFiltration hCoreSidesNonneg hν hDz hzr hzBound hWeighted hS₁ hS
  have hAbsCNonneg : 0 ≤ |C₀| := abs_nonneg C₀
  have hOneLeVarpi : (1 : ℝ) ≤ ϖ := by exact_mod_cast hϖ
  have hVarpiPos : (0 : ℝ) < ϖ := by linarith
  have hS1Lower : (10 : ℝ) ^ 9 ≤ S₁ := hr.hBase3
  have hSLower : (100 : ℝ) ≤ S := hr.hHundredLe7
  have hδ1 : δ ≤ 1 := hr.hInvLeOne
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hr.lo_le2
  have hFourLe6 : (4 : ℝ) ≤ modulus5 := by nlinarith
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLogTermNonneg2 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) hLogSNonneg
  have hLogNonneg : 0 ≤ Real.log (6 * modulus5) := Real.log_nonneg (by linarith)
  have hRatioNonneg : 0 ≤ (modulus5 : ℝ) * Real.log (6 * modulus5) / ϖ := by positivity
  have hSqTermNonneg : 0 ≤ (ϖ : ℝ) * (ν + error + 1) ^ 2 := by positivity
  have hPerIndex := fun i : Fin 3 => node_weight_bounds (nodeChoices i)
  have hSumNonneg : 0 ≤ ∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by linarith [(hPerIndex i).1]) (hDz i)
  have hTotalNonneg : 0 ≤ ∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) + ϖ * (ν + error + 1) ^ 2 +
      modulus5 * Real.log (6 * modulus5) / ϖ + S₁ ^ 6 * Real.log S := by linarith
  have hTotalBound : ∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) + ϖ * (ν + error + 1) ^ 2 + modulus5 * Real.log (6 * modulus5) / ϖ +
      S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 :=
    le_trans (le_mul_of_one_le_left hTotalNonneg (by linarith)) hS
  have hLeSOne : scaledSize ≤ S₁ := by
    have : 0 ≤ (modulus5 : ℝ) / ϖ := by positivity
    linarith
  have hSmallEach : ∀ i, heightZ2 (nodeChoices i) ≤ S / 10 ^ 9 := by
    intro i
    have h1 : heightZ2 (nodeChoices i) ≤ (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) :=
      le_mul_of_one_le_left (hDz i) (by linarith [(hPerIndex i).1])
    have h2 : (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) ≤ ∑ j, (nodeWeight (nodeChoices j) : ℝ) * heightZ2 (nodeChoices j) :=
      Finset.single_le_sum (f := fun j => (nodeWeight (nodeChoices j) : ℝ) * heightZ2 (nodeChoices j))
        (fun j _ => mul_nonneg (by linarith [(hPerIndex j).1]) (hDz j)) (Finset.mem_univ i)
    linarith
  let y : Fin 3 → StructuralData w Γ := fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (z (nodeChoices i))
  have hyR : ∀ i, HasUniformPathApproximation (y i) (4 * scaledSize + δ) ((nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) + S₁ ^ 6 * Real.log S)
      (4 * error + δ) := by
    intro i
    have h := TransferCertificate.smul_compatibility hr (nodeWeight (nodeChoices i)) (by linarith [(hPerIndex i).2]) hLeSOne (hSmallEach i) (hzr i)
    have hR' : (nodeWeight (nodeChoices i) : ℝ) * scaledSize ≤ 4 * scaledSize := mul_le_mul_of_nonneg_right (hPerIndex i).2 hFiltration
    have ho' : (nodeWeight (nodeChoices i) : ℝ) * error ≤ 4 * error := mul_le_mul_of_nonneg_right (hPerIndex i).2 hCoreSidesNonneg
    exact TransferCertificate.pathApprox_mono h (by linarith) le_rfl (by linarith)
  have hVarpiDeltaLe : (ϖ : ℝ) * δ ≤ ϖ * 1 := mul_le_mul_of_nonneg_left hδ1 hVarpiPos.le
  have hVarpiSumLe : (ϖ : ℝ) * ((4 * scaledSize + δ) + (4 * error + δ)) + 4 ≤ modulus5 := by linarith
  have hFirstLeRatio : 4 * scaledSize + δ ≤ modulus5 / ϖ := by
    rw [le_div_iff₀ hVarpiPos]
    have : (4 * scaledSize + δ) * ϖ ≤ (4 * scaledSize + 4 * error + 2) * ϖ :=
      mul_le_mul_of_nonneg_right (by linarith) hVarpiPos.le
    linarith
  rcases em (∃ X₀ : SampleDomain → Γ, Uniform2 X₀) with ⟨X₀, hXZero2⟩ | hno
  swap
  · refine ⟨fun X hX => absurd ⟨X, hX⟩ hno, ?_⟩
    have h0 : familyNorm (combineNodes ϖ modulus5 z) = 0 := by simp [TransferCertificate.familyNorm, hno]
    rw [h0]
    positivity
  obtain ⟨vectors, hz, hfin, hApprox17, hdist, hRest⟩ := IntegerLiftConstruction.exists_integer_lift_points (k := 3) (by norm_num) three_injective hϖ
    (R₀ := modulus5) (z := y) (fun i => (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) + S₁ ^ 6 * Real.log S) hyR hVarpiSumLe X₀ hXZero2
  have hc := hRest (1, 0) three_point_condition_one_zero
  simp only [Nat.cast_ofNat] at hc
  have hScaledNormLe : ∀ v, norm2 ((ϖ : ℝ≥0) • (y v).Y X₀) ≤ 4 * ϖ * ν := by
    intro v
    have h2 : norm2 ((ϖ : ℝ≥0) • (y v).Y X₀) = ϖ * (nodeWeight (nodeChoices v) * norm2 ((z (nodeChoices v)).Y X₀)) := by
      show norm2 (ϖ • (nodeWeight (nodeChoices v) • (z (nodeChoices v)).Y X₀)) = _
      rw [normOf_smul, normOf_smul]
    have h3 : norm2 ((z (nodeChoices v)).Y X₀) ≤ ν := by rw [← TransferCertificate.unselectedFactor_eq_normFromZero _ X₀ hXZero2]; exact hzBound v
    have h5 : (nodeWeight (nodeChoices v) : ℝ) * norm2 ((z (nodeChoices v)).Y X₀) ≤ 4 * ν :=
      calc (nodeWeight (nodeChoices v) : ℝ) * norm2 ((z (nodeChoices v)).Y X₀) ≤ 4 * norm2 ((z (nodeChoices v)).Y X₀) :=
            mul_le_mul_of_nonneg_right (hPerIndex v).2 (normOf_nonneg _)
        _ ≤ 4 * ν := by linarith
    rw [h2]
    calc (ϖ : ℝ) * (nodeWeight (nodeChoices v) * norm2 ((z (nodeChoices v)).Y X₀)) ≤ ϖ * (4 * ν) :=
          mul_le_mul_of_nonneg_left h5 hVarpiPos.le
      _ = 4 * ϖ * ν := by ring
  have hVarpiNuNonneg : 0 ≤ (ϖ : ℝ) * ν := mul_nonneg hVarpiPos.le hν
  have hVarpiCoreNonneg : 0 ≤ (ϖ : ℝ) * error := mul_nonneg hVarpiPos.le hCoreSidesNonneg
  have hNormBound11 : ∀ v, norm2 (vectors v) ≤ 5 * ϖ * (ν + error + 1) := by
    intro v
    have h1 := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm (vectors v) ((ϖ : ℝ≥0) • (y v).Y X₀)
    have h4 := hdist v
    have hV := hScaledNormLe v
    linarith
  have hOneLeSize4 : 1 ≤ modulus5 := by exact_mod_cast (show (1 : ℝ) ≤ modulus5 by linarith)
  have hF := hC₀ w vectors modulus5 hz hfin hOneLeSize4
  have hDegreeSumLe2 : ∑ v, w.d.D (vectors v) ≤ ϖ * ∑ i, (nodeWeight (nodeChoices i) : ℝ) * heightZ2 (nodeChoices i) +
      3 * ϖ * (S₁ ^ 6 * Real.log S) := by
    calc ∑ v, w.d.D (vectors v) ≤ ∑ v, (ϖ : ℝ) * ((nodeWeight (nodeChoices v) : ℝ) * heightZ2 (nodeChoices v) + S₁ ^ 6 * Real.log S) :=
          Finset.sum_le_sum fun v _ => hApprox17 v
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
          ring
  have hSizeLe : ∑ v, norm2 (vectors v) ^ 2 ≤ 75 * ϖ ^ 2 * (ν + error + 1) ^ 2 := by
    calc ∑ v, norm2 (vectors v) ^ 2 ≤ ∑ _v : Fin 3, (5 * ϖ * (ν + error + 1)) ^ 2 :=
          Finset.sum_le_sum fun v _ => pow_le_pow_left₀ (normOf_nonneg _) (hNormBound11 v) 2
      _ = _ := by simp; ring
  have hSqSumNonneg : 0 ≤ ∑ v, norm2 (vectors v) ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  have hLogProductEq : (modulus5 : ℝ) * Real.log (6 * modulus5) = (modulus5 * Real.log (6 * modulus5) / ϖ) * ϖ := by
    field_simp
  have hAbsorbed := div_three_mul_le_of_log_bounds hOneLeVarpi hRatioNonneg hSqSumNonneg hLogProductEq hDegreeSumLe2 hSizeLe hF
  obtain ⟨hA1, hA2, hA3, hA4⟩ := combine_transfer_error_bounds (scaleRatio := modulus5 / ϖ) hOneLeVarpi hCoreSidesNonneg hDeltaNonneg hSumNonneg hLogTermNonneg2 hRatioNonneg hSqTermNonneg hAbsorbed
  have h5 : 5 / (ϖ : ℝ) ≤ 5 := by
    rw [div_le_iff₀ hVarpiPos]
    linarith
  have hcR : (modulus5 : ℝ) / ϖ + (4 * error + δ) + 5 / ϖ ≤ S₁ := by linarith
  have h3 := TransferCertificate.smul_compatibility hr 3 (by norm_num; linarith) hcR (by linarith) hc
  refine ⟨TransferCertificate.pathApprox_mono h3 hA1 hA2 hA3, ?_⟩
  rw [TransferCertificate.unselectedFactor_eq_normFromZero _ X₀ hXZero2]
  exact le_trans (scaled_three_point_transfer_norm_le ϖ hϖ modulus5 y X₀ hXZero2 _ hyR hFirstLeRatio hScaledNormLe) (transfer_norm_expression_le hOneLeVarpi hν hCoreSidesNonneg hδ1)

end ZetaTheory.DefectVanishesOn.ThreeNodeTransfer
