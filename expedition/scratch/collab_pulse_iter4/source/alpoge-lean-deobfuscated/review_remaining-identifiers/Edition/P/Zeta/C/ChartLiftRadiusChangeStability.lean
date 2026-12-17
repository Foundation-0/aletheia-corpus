/- Reading edition
Bounds the distance between normalized truncations at two radii R ≤ R' and deduces
controlled approximation stability of a chart-lifted family under increasing the
truncation radius.
-/

module

public import P.Zeta.C.ControlledApproximationStability
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ChartLift2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate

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

theorem dist_normalizeTrunc_radius_change {y u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hRadiusLe7 : R ≤ R') {o : ℝ}
    (hu : IsBoundedBy u (R / t)) (hud : dist u y ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • y)) (LocalModels.normalizeTrunc R' (t • y)) ≤ 2 * (t * o) + 2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hxu : dist (t • y) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have hDistNormalizeTruncLeOne : dist ((t • y).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • y)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • y).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hTruncNormalizeDistLeOne : dist ((t • y).truncate2 (R' : ℝ≥0)) (LocalModels.normalizeTrunc R' (t • y)) ≤ 1 := by
    have h1 := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • y).truncate2 (R' : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • y).truncate2 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncate_smul_eq_of_bounded_div ht le_rfl hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • y).truncate2 (R' : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R' : ℝ≥0)).dist_le_mul (t • y) (t • u)
    rw [truncate_smul_eq_of_bounded_div ht hRadiusLe7 hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have cc : dist ((t • y).truncate2 (R : ℝ≥0)) ((t • y).truncate2 (R' : ℝ≥0)) ≤ 2 * (t * o) := by
    have := dist_triangle ((t • y).truncate2 (R : ℝ≥0)) (t • u) ((t • y).truncate2 (R' : ℝ≥0))
    rw [dist_comm (t • u)] at this
    linarith
  have h4 := dist_triangle4 (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0)) ((t • y).truncate2 (R' : ℝ≥0))
    (LocalModels.normalizeTrunc R' (t • y))
  linarith [dist_comm (LocalModels.normalizeTrunc R (t • y)) ((t • y).truncate2 (R : ℝ≥0))]

theorem controlledApprox_lift_radius_change {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} (hRadiusLe7 : R ≤ R')
    (z : Fin k → StructuralData w Γ) {o : ℝ} (hz : ∀ v, HasUniformBoundedApproximation (z v) (R / t) o) :
    ControlledApprox (averagedStructuralData hν pt t R z) (averagedStructuralData hν pt t R' z) (4 * o + 4 / t) := by
  classical
  intro X hX
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hScalarCondition : (0 : ℝ) < t := by exact_mod_cast ht
  have hkCastPos : (0 : ℝ) < k := by exact_mod_cast hk
  have hKMulTPos : (0 : ℝ) < k * t := mul_pos hkCastPos hScalarCondition
  have hu0 : ∀ v, ∃ u : w.A.M.F, IsBoundedBy u (R / t) ∧ dist u ((z v).Y X) ≤ o := fun v => hz v X hX
  choose u hu hud using hu0
  have ho : 0 ≤ o := le_trans dist_nonneg (hud ⟨0, hk⟩)
  have hNormalizeRadiiDistBound : ∀ v, dist (LocalModels.normalizeTrunc R (t • (z v).Y X)) (LocalModels.normalizeTrunc R' (t • (z v).Y X)) ≤
      2 * (t * o) + 2 := fun v => dist_normalizeTrunc_radius_change ht hRadiusLe7 (hu v) (hud v)
  obtain ⟨hg, -⟩ := hCoeffBound15
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D, hD⟩ : ∃ D, D = truncatedChartData hν t R z X := ⟨_, rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D', D' = truncatedChartData hν t R' z X := ⟨_, rfl⟩
  have hgg : D.g = D'.g := by rw [hD, hD']; rfl
  have hDZEq : ∀ v, D.z v = LocalModels.normalizeTrunc R (t • (z v).Y X) := fun v => by rw [hD]; rfl
  have hDPrimeZEq : ∀ v, D'.z v = LocalModels.normalizeTrunc R' (t • (z v).Y X) := fun v => by rw [hD']; rfl
  have hDataComparison := LocalModels.dist_supportFiltration_eval_le D D' hgg _ hPtNeZero
  have hSumDistBound : ∑ v, dist (D.z v) (D'.z v) ≤ k * (2 * (t * o) + 2) := by
    calc _ ≤ ∑ _v : Fin k, (2 * ((t : ℝ) * o) + 2) :=
          Finset.sum_le_sum fun v _ => by rw [hDZEq, hDPrimeZEq]; exact hNormalizeRadiiDistBound v
      _ = k * (2 * (t * o) + 2) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hFiberComparison := Filtration2.dist_truncation_le hm (D.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) (D'.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
  have hY : ∀ (Rx : ℕ) (datum4 : LocalModels.Data2 w.A.M k), datum4 = truncatedChartData hν t Rx z X →
      (averagedStructuralData hν pt t Rx z).Y X = ((k : ℝ≥0) * t)⁻¹ • (datum4.supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).center2 := by
    intro Rx datum4 h
    rw [h]
    rfl
  rw [hY R D hD, hY R' D' hD', AuxiliaryTheory.MetricCone.dist_smul_smul]
  have hInvKMulTCoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by
    push_cast
    ring
  have h5 : ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) = 2 * o + 2 / t := by
    field_simp
  have hTwoDivTLeFourDivT : (2 : ℝ) / t ≤ 4 / t := div_le_div_of_nonneg_right (by norm_num) hScalarCondition.le
  rw [hInvKMulTCoe]
  calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (2 * (t * o) + 2)) :=
        mul_le_mul_of_nonneg_left (hFiberComparison.trans (hDataComparison.trans hSumDistBound)) (inv_nonneg.mpr hKMulTPos.le)
    _ ≤ 4 * o + 4 / t := by rw [h5]; linarith

end ZetaTheory.ChartLift2
