/- Reading edition
Combines grading commutation, cancellation, prime filtration estimates, renaming
compatibility and coordinate hyperplane formulas to establish two-coordinate level
compatibility.
-/

import P.NumberFields.I.IndependentLiftCrossLevelCompatibilityPart2
import P.NumberFields.C.CrossLevelTorusEstimateAssemblyPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields

theorem two_coordinate_compat_of_estimates (hIntegralRowCompat : IntegralRowLevelCompatibility)
    (levels : CrossLevelGradingReduction) (comm : CrossLevelOppositeCompatibility)
    (eval_pairing_cancels : CrossLevelSumCancellation) (agreeOn : LowerGradingFiltrationBound) (preliminary_hypotheses :
        StandardPairCompatibilityReduction) (standard : TwoCoordinateRowReduction)
    (move : ColumnTorusRenaming) (coordinate_filtration_renaming : CoordinateFiltrationRenaming) : TwoCoordinateLevelCompatibility :=
  fun lim => standard (preliminary_hypotheses lim hIntegralRowCompat
      (levels move coordinate_filtration_renaming) (cross_level_torus_approx_of_bounds comm eval_pairing_cancels agreeOn))

end ArithmeticCore.NumberFields.AuxiliaryEstimates
