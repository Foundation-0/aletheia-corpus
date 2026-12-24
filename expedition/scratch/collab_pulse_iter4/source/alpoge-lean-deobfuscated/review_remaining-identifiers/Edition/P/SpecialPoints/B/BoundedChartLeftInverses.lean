/- Reading edition
Bounds the chart dimension and base point norm, constructs a bounded left inverse for the
chart matrix and derives uniform chart estimates.
-/

import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.H.HolomorphicLocalChartConstruction
import P.SpecialPoints.G.GrowthFactorMonotonicity

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveBounds3
open PureShimura2 Setup6 K Matrix
variable {D : Datum2} {R b : ℕ}

theorem chart_dimension_le (c : FunctionalTranscendence.ThetaCoordinateChange D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem base_point_norm_le_add_one (s : isBoundedDatum D R) : ‖permutationTags D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (everyAtom.algebraic_height_properties R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem exists_left_inverse2 (s : isBoundedDatum D R) (c : FunctionalTranscendence.ThetaCoordinateChange D) (h : hasBoundedCoords ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, hF, -⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  have : levelPowerOperator (hcLe3 s.1) D.n 0 := ⟨s.2.1.1⟩
  have : levelPowerOperator (hcLe3 s.1) c.N 0 := ⟨(chart_dimension_le c).trans s.2.1.1⟩
  have : smallCols ℂ (hcLe3 s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, hOneLe11, G2⟩ := (ValuationMatrixBounds.complex_bounded_witness (hundred_le_lam (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (le_affineLineGrading_of_le (hcLe3 s.1) _ 30)
    (predicate_bound_at_level (hcLe3 s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec])).1
  rw [A_comp_eq_add] at G2
  exact ⟨G, hOneLe11, fun i j => (everyAtom.algebraic_height_properties _ _ (G2 (i, j, ()))).1⟩

theorem chart_witnesses_of_bounded_matrix (s : isBoundedDatum D R) (c : FunctionalTranscendence.ThetaCoordinateChange D) (h : hasBoundedCoords ℂ R c.B) (l : A 50 R ≤ b) : boundedChartWitnesses D b c := by
  have sBase := s.1
  have n := s.2.1.1
  obtain ⟨G, hOneLe11, G2⟩ := exists_left_inverse2 s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact exists_local_chart_map c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (base_point_norm_le_add_one s) hOneLe11 G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact standardProductBasis ‹_› | exact up ‹_› | exact constantLift sBase (by decide) | with_reducible first | apply Setup6.ad sBase | apply segmentProfile sBase | apply scale2 sBase | apply toPoint2 sBase) l)

variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include g
theorem uniform_matrix_entries_of_valuation (h : ValuationMatrixBounds.QuadraticFormGrowthAtPeriodPoints F) : uniformMatrixEntryBound F := fun D R b s l =>
  have := (J.le_ground_apply g R).trans l
  killing_positive_lattice_bound (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem uniform_chart_witness_bound : uniformChartWitnessBound (hxPolar F) := fun _ R _ s l c h => chart_witnesses_of_bounded_matrix s c h.1 ((ValuationMatrixBounds.A_iterate_le_iterate g R (i := 0) (k := 9)).trans (ValuationMatrixBounds.iterate_le_of_scale_le g l))
end PureShimuraBounds2.EffectiveBounds3
