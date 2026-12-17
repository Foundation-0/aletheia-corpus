/- Reading edition
Combines the dual assembly chain to prove an Ackermann bound ack 28 (g+n+d+5), and derives
from it explicit points, height, dual and auxiliary bound specifications.
-/

import P.Arithmetic.D.DualBoundAssemblyChain
import P.AbelianHeights.W.WeierstrassAlgebraicProperties
import P.AbelianHeights.W.WeierstrassSubtractionFormulas
import P.AbelianHeights.S.SmoothWeierstrassModel
import P.AbelianHeights.W.WeierstrassJacobianSmoothness
import P.AbelianHeights.E.EllipticAbelianVariety
import P.AbelianHeights.A.ArchimedeanTopFormBounds
import P.AbelianHeights.A.AbelianVarietyProducts
import P.AbelianHeights.G.GoodReductionBaseChange
import P.AbelianHeights.E.EverywhereGoodReductionExample
import P.AbelianHeights.T.TopFormHeightFiniteness

namespace ArithmeticCore.Effective.DualAssembly
open ArithmeticCore.AbelianHeights2 ArithmeticCore.AbelianHeights2.Neron2 ArithmeticCore.AbelianHeights2.Dual ArithmeticCore.Effective.TwoPoleHeights

theorem ack_bound_explicit : IdealHeightBound2 fun g n d => ack 28 (g + n + d + 5) :=
  height_bound_assembly4 dual_step_consequence dual_points_input dual_points_consequence dual_auxiliary_reduction dual_foundation_triple dual_reduction_assembly dual_points_reduction_bound dual_height_jump dual_final_assembly small _ _ _ _ _ _
    projective_level_ack_bound (fun g n => ⟨projectiveLevelBound_pos g n, (((by decide : Even 8).mul_right _).mul_right _), dvd_mul_left _ _⟩)
    squared_level_factor_estimate integral_model_height_bound_ack fun g n d => ⟨projective_height_error_le_ack g n d, le_rfl⟩

theorem dual_spec_holds : faltingsHeightLeFormBound :=
  faltings_comparison chart_baseChange_stable log_lattice_lower_bound_descent le_finLogNorm_of_local_bounds

theorem importedStableNeronHeightBound : NeronIdealHeightBound fun g n d => ack 28 (g + n + d + 5) :=
  (neron_faltings_bounds_of_ideal equivariant_lift_exists dual_spec_holds _ ack_bound_explicit).1

theorem height_bound_ack : FaltingsHeightBound2 fun g n d => ack 28 (g + n + d + 5) :=
  (neron_faltings_bounds_of_ideal equivariant_lift_exists dual_spec_holds _ ack_bound_explicit).2

theorem importedAllVarietiesOccurInFamilies : AllVarietiesOccurInFamilies2 := families_step_of_theta_height_bound dual_points_input dual_reduction_extension dual_final_assembly small _ _ projective_level_ack_bound

theorem dual_bound_holds : ArchimedeanTopFormBound :=
  archimedean_top_form_bound dual_points_input dual_points_consequence dual_foundation_triple dual_final_assembly small (top_form_height_finiteness dual_foundation dual_foundation_step dual_points_input dual_auxiliary_reduction dual_reduction_witness)
    dual_spec_holds _ _ _ projective_level_ack_bound height_bound_ack

theorem auxiliary_spec_holds : ProperModelsAllDimensions :=
  exists_good_reduction_abelian_variety good_reduction_base_change abelian_variety_products weierstrass_sub_morphism weierstrass_algebraic_props elliptic_abelian_variety weierstrass_chart_smooth smooth_weierstrass_model

end ArithmeticCore.Effective.DualAssembly
