/- Reading edition
Combines density and counting hypotheses in a curve point argument by identifying two
definitions of the set of points.
-/

module
public import P.Arithmetic.U.UniformityCountingStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves

theorem curve_point_reduction_of_density_count : FibrePlaceCountReduction := by
  intro hDensity hModel F K _ _ _ hK t ht Z
  have hPoints : ArithmeticResults.Curves2.points2 F K = positive_genus_bound_after_three_jumps F K := rfl
  rw [hPoints]
  exact hModel F K (hDensity F K hK) t _ ht le_rfl Z

end ArithmeticCore.HankelDeterminantsAndCurves
