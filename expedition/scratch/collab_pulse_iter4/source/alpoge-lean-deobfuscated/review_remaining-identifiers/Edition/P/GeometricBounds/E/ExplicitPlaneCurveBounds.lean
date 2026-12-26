/- Reading edition
Derives a computable explicit plane curve height bound from iterated jump estimates, then
deduces the general plane curve bound, an explicit instance, cofinite good reduction, and
an explicit source height bound.
-/

import P.GeometricBounds.P.PlaneCurveHeightResultsAssembly
import P.GeometricBounds.U.UniformGrowthToHigherGenusPlaneHeight
import P.GeometricBounds.P.PlaneCurvePrimitivePointBounds
import P.GeometricBounds.T.TwoStepMordellConeBound

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2
open V.Vojta

theorem explicit_plane_curve_bound : MordellThreeStepConeBound := by
  have good : Good (nestedBound2 22) := by
    rw [iteratedJumpBound_succ 21, iteratedJumpBound_succ 20]
    exact Cone.twenty_jumps_good.jump2.jump2
  rw [MordellThreeStepConeBound, iteratedJumpBound_succ 22]
  exact ⟨computable_amplify_growth _ importedPointHeightDiagonal.1, fun _ _ three le =>
    PlaneCurveHeights.plane_height_jump_of_point_height PlaneCurveHeights.grid_extension_and_elimination.2.2.1 good importedPointHeightDiagonal.2 three le⟩

theorem plane_curve_height_bound : HigherGenusPlanePointHeight := PlaneCurveHeights.higher_genus_plane_height_of_uniform explicit_plane_curve_bound.2

theorem explicit_bound_instance (s δ : ℕ) (three : 3 ≤ δ) (le : δ ≤ s) :
    PrimitivePointHeightBound δ (1 / (s + 1)) (Real.exp (nestedBound2 23 s)) :=
  point_bound_of_plane_curve_bound three (by omega) (by positivity) (explicit_plane_curve_bound.2 s δ three le)

theorem good_reduction_almost_everywhere : GoodReductionAlmostEverywhere := PlaneCurveHeights.grid_extension_and_elimination.2.2.2.2

theorem explicit_source_height_bound (s g : ℕ) (pos : 0 < g) (le : g ≤ s) (F : Type) [Field F] [NumberField F] (hF : finrank ℚ F ≤ s)
    (A : Subalgebra F F⸨X⸩) (hA : IsPointedCurve2 g A) : ArithmeticHeightBound g A ((1 + 1 / (s + 1)) *
      (primeSum2 {w : FinitePlace F | ¬ HasSmoothIntegralModel g A w.1} + Real.log |(discr F : ℝ)|) + nestedBound2 22 s) := by
  have fin := good_reduction_almost_everywhere F g A pos hA
  have h := importedPointHeightDiagonal.2 s g pos le F hF A fin.toFinset hA fun w hw =>
    not_not.1 fun hMem => hw (fin.mem_toFinset.2 hMem)
  rwa [fin.coe_toFinset] at h

end ArithmeticCore.MilnorWood2
