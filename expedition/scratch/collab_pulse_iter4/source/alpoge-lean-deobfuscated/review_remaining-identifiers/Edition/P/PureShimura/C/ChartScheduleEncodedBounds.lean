/- Reading edition
Encodes several auxiliary polynomial bound functions at Ackermann levels ten through
forty-three and deduces an explicit level bound for the chart schedule constant.
-/

import P.SpecialPoints.G.GrowthBoundExistentials
import P.PureShimura.W.WronskianHeightParameterBounds

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W W.Closure4 A Filter Topology
theorem base_bound_encoded {rank9 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 rank9) {n : ℕ} (_ : n ≤ rank9) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 10 rank9) fun x => nestedDegreeBound n x := by
  simp only [nestedDegreeBound]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem degree_bound_comp_encoded {rank9 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 rank9) {e : ℕ} (_ : e ≤ rank9) {Y : ℝ → ℝ} (hy : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 10 rank9) Y) : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 22 rank9) fun x => heightParameterBound e (Y x) := by
  simp only [heightParameterBound]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact hy.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem construction_cost_encoded {rank9 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 rank9) {e : ℕ} (_ : e ≤ rank9) {N Y B : ℝ → ℝ} (hn : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 29 rank9) N) (hy : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 29 rank9) Y) (hb : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 29 rank9) B) :
    PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 40 rank9) fun x => auxiliaryPowerBound e (N x) (Y x) (B x) := by
  simp only [auxiliaryPowerBound]
  repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact hy.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact hn.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact hb.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
theorem cubic_bounds_encoded {rank9 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 rank9) {e : ℕ} (l : e ≤ rank9) {Y : ℝ → ℝ} (hy : PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 10 rank9) Y) :
    PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 43 rank9) (fun x => Y x * (Y x * (e + 1) ^ e * Y x)) ∧ PureShimuraBounds2.Schedule.PolynomialGrowth2 (PureShimuraBounds2.A 43 rank9) fun x => combinedHeightBound2 e (Y x) x x := by
  simp only [combinedHeightBound2]
  constructor <;> repeat' first | (with_reducible first | apply PureShimuraBounds2.Schedule.growth_add2 hContainsSL | apply PureShimuraBounds2.Schedule.pm hContainsSL | apply PureShimuraBounds2.Schedule.scale2 hContainsSL | exact PureShimuraBounds2.Schedule.growth_id hContainsSL | exact hy.mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | exact (degree_bound_comp_encoded hContainsSL l hy).mono (PureShimuraBounds2.Setup6.ack_iterate_mono_index (by decide)) | apply construction_cost_encoded hContainsSL l | exact PureShimuraBounds2.Schedule.weight_polynomial_matrix_bound hContainsSL | exact PureShimuraBounds2.Schedule.two_pow_mono hContainsSL | exact PureShimuraBounds2.Schedule.hStep16 hContainsSL | apply PureShimuraBounds2.Schedule.growth_const2 hContainsSL | apply PureShimuraBounds2.Setup6.toPoint2 hContainsSL | apply PureShimuraBounds2.Setup6.ad hContainsSL | apply PureShimuraBounds2.Setup6.segmentProfile hContainsSL | apply PureShimuraBounds2.Setup6.scale2 hContainsSL | (apply PureShimuraBounds2.Setup6.standardProductBasis; assumption) | assumption) | exact PureShimuraBounds2.Setup6.constantLift hContainsSL (by decide)
end PureShimura2.ModelValuationsAndHeights.K
namespace PureShimura2.ModelValuationsAndHeights.K
open Matrix MvPolynomial W W.Closure4 A Filter Topology
theorem chart_schedule_bound_exists {rank9 : ℕ} (hContainsSL : PureShimuraBounds2.ScaleAtLeast65536 rank9) (bs : ThetaBaseExistence) (model_chart_reduction_bridge_holds : ModelChartReductionBridge) (pr : SubdataAndModularForms.QuotientGrowthBound) (down2 : PrimeZeroLocusOpenDense) (cast_val_of_dvd : PeriodRepresentationOfChartBounds) (sd : DenseTransverseLinearMaps) {n : ℕ} (h0 : n ≤ rank9) :
    ∃ c ≤ PureShimuraBounds2.A 43 rank9, PureShimuraBounds2.Schedule.rowSchedule (fun h : ModelValuationsAndHeights.heightBound24 => h n) c := by
  obtain ⟨k, h1, hk⟩ : ∃ c ≤ PureShimuraBounds2.A 43 rank9, ∀ e ≤ n, (∀ x : ℝ, x ≥ 0 → |nestedDegreeBound n x * (nestedDegreeBound n x * (e + 1) ^ e * nestedDegreeBound n x)| ≤ (x + 2) ^ c) ∧
      ∀ x : ℝ, x ≥ 0 → |combinedHeightBound2 e (nestedDegreeBound n x) x x| ≤ (x + 2) ^ c := ⟨_, le_rfl, fun e l => cubic_bounds_encoded hContainsSL (l.trans h0) (base_bound_encoded hContainsSL h0)⟩
  refine ⟨k, h1, fun D r M w z Δ hn hM E β lam B hB hL Ξ hXi => ?_⟩
  clear h1
  obtain ⟨cd, c⟩ := ex model_chart_reduction_bridge_holds hL.1
  obtain ⟨boundParams, hOneLeY, y2, hCubeAux, hDeltaFourth⟩ := parameter_bounds_le_coord_function E hn hM
  have e1 : ((nestedDegreeBound n Δ : ℕ) : ℝ) = nestedDegreeBound n (Δ : ℝ) := by simp [nestedDegreeBound]
  have hLogNonneg : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (by simp)
  have hDeltaNonneg : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  refine c.chart2 E bs down2 pr sd cast_val_of_dvd hB hL hOneLeY y2 hCubeAux hDeltaFourth ?_ Ξ hXi (le_trans ?_ ((le_abs_self _).trans ((hk _ boundParams).2 _ (by positivity))))
  · have := (le_abs_self _).trans ((hk _ boundParams).1 _ hDeltaNonneg)
    rw [← e1] at this
    exact_mod_cast this
  · have h1 : nestedDegreeBound n (Δ : ℝ) ≤ nestedDegreeBound n (Δ + B + Real.log (1 + Ξ.card)) := by
      simp only [nestedDegreeBound]
      gcongr <;> linarith
    have h2 : 0 ≤ nestedDegreeBound n (Δ : ℝ) := e1 ▸ Nat.cast_nonneg _
    rw [e1]
    generalize nestedDegreeBound n (Δ : ℝ) = a, nestedDegreeBound n (Δ + B + Real.log (1 + Ξ.card)) = b at h1 h2
    have h3 := h2.trans h1
    simp only [combinedHeightBound2, auxiliaryPowerBound, heightParameterBound]
    gcongr <;> linarith
end PureShimura2.ModelValuationsAndHeights.K
