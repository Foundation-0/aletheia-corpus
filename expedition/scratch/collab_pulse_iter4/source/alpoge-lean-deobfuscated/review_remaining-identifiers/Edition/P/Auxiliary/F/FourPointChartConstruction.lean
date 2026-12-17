/- Reading edition
Constructs four-point chart data from integers 0 < a < c, computes its first rows and
integrality, and assembles a height bound for an abc-type configuration with explicit
logarithmic error terms.
-/

module
public import P.Auxiliary.G.GluedFiberChartPropertiesPart2
public import P.Analytic.N.NineModuleAggregateImport
import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

variable {M : FiniteRankModel.{0} ℚ} {a c : ℕ}

def fourPointConfiguration (ha : 0 < a) (hac : a < c) (z : Fin 4 → M.F) (ρ : Fin 4 → ℕ) (h : ∀ v, LocalModels.IsIntegerStep (z v) (ρ v)) :
    LocalModels.Data2 M 4 where
  g := ![!![1, 0; 0, 1], !![-1, 1; 1, 0], !![0, 1; 1, 0], !![(c : ℚ), -(a : ℚ); 0, 1]]
  det v := by fin_cases v <;> simp [Matrix.det_fin_two, (ha.trans hac).ne']
  pairwise_first_rows_independent v w h := by
    fin_cases v <;> fin_cases w <;> simp [ha.ne', hac.ne, hac.ne', (ha.trans hac).ne', @eq_comm ℚ 0] at h ⊢
  z := z
  R := ρ
  int := h

variable (ha : 0 < a) (hac : a < c)

private theorem norm_le_radius_of_integerStep (hM : M.mass2 = 1) {z : M.F} {ρ : ℕ} (h : LocalModels.IsIntegerStep z ρ) : MetricCone.norm2 z ≤ ρ :=
  have m := grid_bounded_one_iff_integer_step.2 h
  (sq_le_sq₀ (normOf_nonneg z) ρ.cast_nonneg).1 <|
    (Filtration2.norm_sq_le_of_step_bounds m.2.1 m.2.2).trans (mul_le_of_le_one_right (sq_nonneg _) hM.le)

theorem fourPointData_first_rows (z : Fin 4 → M.F) (ρ h) : (fun v => (fourPointConfiguration ha hac z ρ h).g v 0) =
    ![![1, 0], ![-1, 1], ![0, 1], ![(c : ℚ), -(a : ℚ)]] := by
  funext v i
  fin_cases v <;> fin_cases i <;> rfl

theorem fourPointData_isAdapted (z : Fin 4 → M.F) (ρ h) : (fourPointConfiguration ha hac z ρ h).IsAdapted (1, -1) := by
  have hc : (0 : ℚ) < c + a := by positivity
  refine ⟨by simp, fun v => ?_⟩
  fin_cases v <;> (simp [LocalModels.Data2.ratio_scalar_descends, fourPointConfiguration]; try linarith)

theorem fourPoint_genericFiber_norm_le (hM : M.mass2 = 1) {z₀ z₁ zLast y : M.F} (ρ) (h : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, y] v) (ρ v)) :
    MetricCone.norm2 ((fourPointConfiguration ha hac _ ρ h).eval2 (1, -1)) ≤
      MetricCone.norm2 (genericFiberOrZero hM (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y := by
  have h0 : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, 0] v) (ρ v) := fun v => by
    fin_cases v
    exacts [h 0, h 1, h 2, LocalModels.IsIntegerStep.topPath.mono (Nat.zero_le _)]
  set E := fourPointConfiguration ha hac _ ρ h
  set E₀ := fourPointConfiguration ha hac _ ρ h0
  have hp : ((1 : ℚ), (-1 : ℚ)) ≠ 0 := by simp
  have hDistLe : dist (E.supportFiltration.eval2 (1, -1)) (E₀.supportFiltration.eval2 (1, -1)) ≤ MetricCone.norm2 y := by
    refine (LocalModels.dist_supportFiltration_eval_le E E₀ rfl (1, -1) hp).trans_eq ?_
    simp [Fin.sum_univ_four, E, E₀, fourPointConfiguration, MetricCone.norm2]
  obtain ⟨D, hg, hz, -⟩ := exists_data (standardThreePoints_injective (K := ℚ)) (z := ![z₀, z₁, zLast])
    (ρ := fun v => ρ (Fin.castSucc v)) fun v => by
      fin_cases v
      exacts [h 0, h 1, h 2]
  have drop : E₀.supportFiltration.eval2 (1, -1) = D.supportFiltration.eval2 (1, -1) := by
    have := LocalModels.support_genericFiber_reindex_translate D E₀ Fin.castSuccEmb 0 (fun v => ?_) (fun v => ?_) (fun w hw => ?_)
      (1, -1) 1 one_ne_zero
    · simpa [Filtration2.translate_zero] using this
    · rw [hg]
      fin_cases v
      exacts [⟨1, by ext i; fin_cases i <;> simp [E₀, fourPointConfiguration, LocalModels.chartMatrix, zeroOneInfinity]⟩,
        ⟨-1, by ext i; fin_cases i <;> simp [E₀, fourPointConfiguration, LocalModels.chartMatrix, zeroOneInfinity]⟩,
        ⟨1, by ext i; fin_cases i <;> simp [E₀, fourPointConfiguration, LocalModels.chartMatrix, zeroOneInfinity]⟩]
    · rw [hz]
      fin_cases v <;> simp [E₀, fourPointConfiguration, Filtration2.translate_zero]
    · fin_cases w
      exacts [(hw ⟨0, rfl⟩).elim, (hw ⟨1, rfl⟩).elim, (hw ⟨2, rfl⟩).elim, rfl]
  have integrable_homotopy_integrand : ∀ v, ∃ r, LocalModels.IsIntegerStep (![z₀, z₁, zLast] v) r := fun v => ⟨_, hz ▸ D.int v⟩
  have hFiberEq : ∀ {s : ℚ × ℚ}, s ≠ 0 → genericFiberOrZero hM (zeroOneInfinity ℚ) ![z₀, z₁, zLast] s = D.supportFiltration.eval2 s := fun hs => by
    rw [← hz]
    exact gluedFiber_eq_genericFiber hM D (zeroOneInfinity ℚ) (fun v => ⟨1, by rw [hg, one_smul]⟩) hs
  have hEval := norm_gluedFiber_const hM standardThreePoints_injective integrable_homotopy_integrand hp (s' := (0, 1)) (by simp)
  rw [hFiberEq hp] at hEval
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ (fourPointData_isAdapted ha hac _ ρ h), ← hEval, ← drop]
  linarith [dist_triangle (E.supportFiltration.eval2 (1, -1)) (E₀.supportFiltration.eval2 (1, -1)) 0,
    show MetricCone.norm2 (E.supportFiltration.eval2 (1, -1)) = dist (E.supportFiltration.eval2 (1, -1)) 0 from rfl,
    show MetricCone.norm2 (E₀.supportFiltration.eval2 (1, -1)) = dist (E₀.supportFiltration.eval2 (1, -1)) 0 from rfl]

theorem fourPoint_genericFiber_integerStep (z : Fin 4 → M.F) (ρ h) :
    LocalModels.IsIntegerStep ((fourPointConfiguration ha hac z ρ h).eval2 (1, -1)) (∑ v, ρ v) := by
  rw [← LocalModels.Data2.supportFiltration_eval_of_adapted _ (fourPointData_isAdapted ha hac z ρ h)]
  exact LocalModels.Data2.supportFiltration_eval_boundedBy _ (by simp)

theorem exists_four_point_auxiliary {A : ArithmeticModel} {d : DegreeTheory A} {C : ℝ} (hFourPoint : d.FourPointAbcBound C) {a b c : ℕ}
    (h : 0 < a ∧ a ≤ b ∧ a + b = c ∧ Nat.Coprime a b) {z₀ z₁ zLast y : A.M.F} {ρ₀ ρ₁ : ℕ} (hRhoZeroPos : 1 ≤ ρ₀) (hRhoOnePos : 1 ≤ ρ₁)
    (fin : ∀ v, A.isFiniteBasic (![z₀, z₁, zLast, y] v)) (int : ∀ v, LocalModels.IsIntegerStep (![z₀, z₁, zLast, y] v) (![ρ₀, ρ₀, ρ₀, ρ₁] v))
    (ν : ArithmeticModel.LocalPointData A) : ∃ h' : A.M.F, A.isFiniteBasic h' ∧ LocalModels.IsIntegerStep h' (3 * ρ₀ + ρ₁) ∧
      MetricCone.norm2 h'.center2 ≤ (3 * ρ₀ + ρ₁ : ℕ) ∧ ((∀ ℓ ∈ ν.supp, ¬ (ℓ : ℕ) ∣ a * b * c * (a + c)) →
      -d.adjustedD ν y + A.valuationPairingSum a y z₀ + A.valuationPairingSum b y z₁ + A.valuationPairingSum c y zLast + d.laurentVolumeCorrection y z₀ ρ₁ ρ₀ (c / a) ≤
        Real.log c * (MetricCone.norm2 y.center2 * (MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y) +
          9 * ρ₁ ^ 2) + (d.adjustedD ν z₀ + d.adjustedD ν z₁ + d.adjustedD ν zLast) - d.adjustedD ν h' +
          C * (3 * ρ₀ + ρ₁ : ℕ) ^ 3 * Real.log (2 * (3 * ρ₀ + ρ₁ : ℕ))) := by
  obtain ⟨ha, hab, hsum, hcop⟩ := h
  have hac : a < c := by omega
  set E := fourPointConfiguration ha hac _ _ int
  set h' := E.eval2 (1, -1)
  have hWeightEq : E.degree2 = 3 * ρ₀ + ρ₁ := by
    simp [LocalModels.Data2.degree2, E, fourPointConfiguration, Fin.sum_univ_four]
    ring
  have hProp : LocalModels.IsIntegerStep h' (3 * ρ₀ + ρ₁) := by
    have := fourPoint_genericFiber_integerStep ha hac _ _ int
    simp only [Fin.sum_univ_four] at this
    convert this using 1
    simp
    ring
  have hNormTriangle : MetricCone.norm2 h' ≤ MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y :=
    fourPoint_genericFiber_norm_le ha hac A.mass _ int
  have center_le_of_valuation_below : MetricCone.norm2 h'.center2 ≤ MetricCone.norm2 h' := Filtration2.norm_truncation_le (L := A.M.Sub Unit) A.mass _
  refine ⟨h', ArithmeticModel.finite_basic_data_fiber E fin _, hProp, center_le_of_valuation_below.trans (norm_le_radius_of_integerStep A.mass hProp), fun hν => ?_⟩
  have key : -d.adjustedD ν y + A.valuationPairingSum a y z₀ + A.valuationPairingSum b y z₁ + A.valuationPairingSum c y zLast + d.laurentVolumeCorrection y z₀ ρ₁ ρ₀ (c / a) ≤
      Real.log c * MetricCone.norm2 y.center2 * MetricCone.norm2 h'.center2 + 9 * ρ₁ ^ 2 * Real.log c +
        (d.adjustedD ν z₀ + d.adjustedD ν z₁ + d.adjustedD ν zLast) - d.adjustedD ν h' + C * E.degree2 ^ 3 * Real.log (2 * E.degree2) :=
    hFourPoint a b c E ρ₀ ρ₁ ν ha hab hsum hcop hRhoZeroPos hRhoOnePos fin rfl (fourPointData_first_rows ha hac _ _ _) hν
  rw [hWeightEq] at key
  have hLogLe : Real.log c * MetricCone.norm2 y.center2 * MetricCone.norm2 h'.center2 ≤
      Real.log c *
        (MetricCone.norm2 y.center2 * (MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) ![z₀, z₁, zLast] (0, 1)) + MetricCone.norm2 y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (center_le_of_valuation_below.trans hNormTriangle) (normOf_nonneg _))
      (Real.log_natCast_nonneg c)
  linarith

end AuxiliaryTheory.GrowthScaleModels
