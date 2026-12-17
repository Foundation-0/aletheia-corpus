/- Reading edition
Combines geometric reductions and atlas estimates to obtain uniform height bounds for
hypersurfaces, canonical divisors and logarithmic divisors.
-/

import P.Arithmetic.E.ExplicitTowerParameterBounds
import P.Arithmetic.T.TowerMajorantForHeightErrors
import P.Arithmetic.L.LangBoundsToEffectiveHeightEstimates
import P.Vojta.A.AtlasHeightAndDiscriminantEstimates

namespace ArithmeticCore.VarietyHeights
open ArithmeticCore.V ArithmeticCore.EffectiveTranscendence

theorem uniform_variety_height_bound : ExplicitLogFormHeightBound := variety_height_reductions.2 main_period_bound

theorem uniform_hypersurface_height_bound : UniformHypersurfaceHeightBound := by
  have lang := main_lang_bound
  unfold MainLangBound at lang
  have h := hypersurface_bound_of_lang_bound lang
  beta_reduce at h
  exact h

theorem uniform_canonical_height_bound : UniformCanonicalHeightBound :=
  height_bounds_of_tower_majorant ExplicitTowerBounds.level_step_le_tower_bound AtlasAssembly.explicit_atlas_point_bounds

theorem uniform_log_divisor_height_bound : UniformLogDivisorHeightBound :=
    truncated_bounds_from_place_facts arithmetic_proof_inputs.productFormulaProperties _ _
    uniform_canonical_height_bound

end ArithmeticCore.VarietyHeights
