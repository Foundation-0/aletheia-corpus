/- Reading edition
Shows that the chart-glued generic fiber of a constant integer-step filtration scales by
k, then proves controlled approximation between a constant-input chart lift and the
original family.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GenericFiberBinaryBoxAdditivity
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.G.GluedFiberChartProperties
import P.Auxiliary.S.StandardThreePointsAndReduction
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.PrimeCoordinates.T.TowerInterpolationAndScaleEstimates
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ChartLift2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate

variable {w : ZeroEstimates.Setup2}

private theorem genericFiber_const_eq_smul {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : LocalModels.IsIntegerStep L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun _ => L) R (fun _ => hL)).supportFiltration.eval2 p = (k : ℝ≥0) • L := by
  set D := gradedDataOfIntegralMatrices (A := w.A) (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.mass2 = 1 := mass_sub_eq_one w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with hNEq3
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = LocalModels.chartMatrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, gradedDataOfIntegralMatrices, chartMatrix, LocalModels.chartMatrix, N, ]
  have hNormLe : norm2 (D.supportFiltration.eval2 p) ≤ k * norm2 L := by
    have h1 := (GrowthScaleModels.dist_and_norm_gluedFiber_le hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [GrowthScaleModels.gluedFiber_eq_genericFiber_of_eq hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, pairing2 (D.z v) L ≤ pairing2 (D.supportFiltration.eval2 p) L := LocalModels.scaled_adjoint_product_nonneg D p hp L
  have hsum : ∑ v, pairing2 (D.z v) L = k * norm2 L ^ 2 := by
    have hz : ∀ v, pairing2 (D.z v) L = norm2 L ^ 2 := fun _ => inner_self L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_eq_norm_sq_sub_inner (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L)
  rw [normOf_smul, inner_smul_right2] at hd
  have hF0 := normOf_nonneg (D.supportFiltration.eval2 p)
  have hNormNonneg := normOf_nonneg L
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : norm2 (D.supportFiltration.eval2 p) ^ 2 ≤ (k * norm2 L) ^ 2 := pow_le_pow_left₀ hF0 hNormLe 2
  have hle : dist (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.supportFiltration.eval2 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.supportFiltration.eval2 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem truncate_smul_eq_self_of_bounded {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : IsBoundedBy u (R / t)) : (t • u).truncate2 (R : ℝ≥0) = t • u := by
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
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

private theorem dist_approx_smul_le_of_bounded {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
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
    rw [truncate_smul_eq_self_of_bounded ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • x)) ((t • x).truncate2 (R : ℝ≥0)), dist_comm (t • u) (t • x)]

theorem controlledApprox_lift_const {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : StructuralData w Γ) {o : ℝ}
    (hR : HasUniformBoundedApproximation y (R / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := hCoeffBound15.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := LocalModels.normalizeTrunc R (t • y.Y X) with hLDef
  have hL : LocalModels.IsIntegerStep L R := LocalModels.boundedBy_rounded_truncation R _
  have hApplied := genericFiber_const_eq_smul hν L R hL hPtNeZero
  have hY : (averagedStructuralData hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).center2 := by
    rw [← hApplied]
    rfl
  have hMeanZero : (t • y.Y X).mean2 = 0 := by
    rw [Filtration2.degree_smul, y.mean X hX, mul_zero]
  have hCentered : (t • y.Y X).center2 = t • y.Y X := by
    have h := PrimeCoordinates.LevelStepLifting.dist_centered_eq_abs_first_moment hm (t • y.Y X)
    rw [hMeanZero, abs_zero] at h
    exact dist_eq_zero.1 h
  have hNeZero : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have hYEq : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).center2) := by
    rw [hCentered, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hNeZero, one_smul]
  rw [hY, Filtration2.truncation_smul]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.center2)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.center2))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).center2)) := by rw [← hYEq]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.center2 (t • y.Y X).center2) := by
        rw [AuxiliaryTheory.MetricCone.dist_smul_smul, AuxiliaryTheory.MetricCone.dist_smul_smul]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (Filtration2.dist_truncation_le hm L (t • y.Y X)).trans (dist_approx_smul_le_of_bounded ht hu hud)
    _ = 2 * o + 1 / t := by
        have hCardNe2 : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) hScalarCondition.le
        linarith

end ZetaTheory.ChartLift2
