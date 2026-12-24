/- Reading edition
Derives lower bounds for admissible growth functions, preserves domain size bounds under
iteration and expands a 99-fold iterate by up to three applications.
-/

import P.SpecialPoints.I.IteratedScaleMonotonicity
import P.SpecialPoints.C.CoreQuantitativeTheoremAssembly

set_option autoImplicit false
namespace PureShimuraBounds2.J
open PureShimura2
variable {F : Sc} {D : Datum2} {R : ℕ}
def DominatesNineAckIterates (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem ground_dominates_nine_ack_iterates (g : MonotoneWithAckermannLowerBound F) : DominatesNineAckIterates F := g.le
theorem complex_right_base_supplement : K.polynomialClosureProperties ℂ := K.P.right_base_of_compatible_forms ℂ
theorem real_right_base_supplement : K.polynomialClosureProperties ℝ := K.P.right_base_of_compatible_forms ℝ
theorem hAtZero3 (g : StrongGrowth F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.hAtZero3 R)
theorem domain_bound_ground_iterate (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D R) (j : ℕ) : isBoundedDatum D (F^[j] R) := isBoundedDatum_mono s (ground_iterate_mono_count g j.zero_le R)
theorem iterate99_unfold_once (F : Sc) (R : ℕ) : hxPolar F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem iterate99_unfold_twice (F : Sc) (R : ℕ) : hxPolar F R = F (F (F^[97] R)) := (iterate99_unfold_once F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem iterate99_unfold_thrice (F : Sc) (R : ℕ) : hxPolar F R = F (F (F (F^[96] R))) := (iterate99_unfold_twice F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem logT_three (b : ScaleAtLeast65536 R) : logT 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem hPoly2 (g : MonotoneWithAckermannLowerBound F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((Setup6.ack_iterate_mono_index (by decide)).trans (g.le R))
theorem ack_iterates_apply_le_iterate99 (g : MonotoneWithAckermannLowerBound F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ hxPolar F R := Setup6.nat_le_iterate_of_bound g h
end PureShimuraBounds2.J
