/- Reading edition
Transfers a divisorial Lang bound to smooth hypersurfaces using the size parameter (g +
2)⁶ and derives an explicit logarithmic divisor estimate.
-/

import P.Arithmetic.E.ExplicitTowerBoundConclusions
import P.Arithmetic.B.BoundedIntegerMultipleByCharacteristicPoly
import P.Arithmetic.P.ProjectiveChartReductionToPairs
import P.Arithmetic.F.FiniteSupportAndTruncatedPlaceSums
import P.Arithmetic.G.GeometricReductionsForVarietyHeights
import P.Vojta.H.HypersurfaceModelConstruction
import P.Vojta.S.SmoothHypersurfaceLogForms
import P.Vojta.P.PrimalityOfSmoothHomogeneousPolynomials

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V ArithmeticCore.ProofSteps ArithmeticCore.EffectiveTranscendence

theorem hypersurface_bound_of_lang_bound {A : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (h : EffectiveHeights.LangBound2 (fun _ P m f => ∀ i, IsDivisorialForm2 P m 0 (f i)) A e err) :
    HypersurfaceHeightBound2 (fun g => e ((g + 2) ^ 6)) fun g => err ((g + 2) ^ 6) :=
  chart_bounds_of_divisorial_bounds importedCharts.prime_of_smooth_homogeneous
      importedCharts.exists_prime_hypersurface_model importedCharts.coordinate_div_last_partial_is_log_form
    (integer_multiple_of_charpoly_bound arithmetic_proof_inputs.charpoly) (fun _ _ => is_divisorial_form_of_pair_form) A e err h

theorem degree_dependent_hypersurface_bound : DegreeDependentHypersurfaceBound := by
  have lang := main_sharp_lang_vojta
  unfold MainSharpLangVojta ProofSteps.ImportedSharpLangVojtaWith at lang
  have h := hypersurface_bound_of_lang_bound lang
  beta_reduce at h
  exact h

theorem degree_dependent_log_divisor_bound : DegreeDependentLogDivisorBound :=
    truncated_bounds_from_place_facts arithmetic_proof_inputs.productFormulaProperties _ _
    AtlasAssembly.explicit_atlas_place_bound

end ArithmeticCore.VarietyHeights
