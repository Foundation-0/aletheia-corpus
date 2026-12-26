/- Reading edition
Characterizes ceilings through half-open intervals and writes the index weight of a
generic fiber step as an indicator sum over ranges. Integrating this sum gives the fiber's
D-value as a negative finite sum.
-/

import P.NumberFields.G.GenericFiberStepsAndDegreeFormulaPart3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticCore.NumberFields.BoxEstimates.Lengths
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination ArithmeticCore.NumberFields ArithmeticCore.NumberFields.SlopeEstimates AuxiliaryTheory.LocalModels

namespace GenericFiberDegreeSum

theorem mem_unit_interval_iff_ceil_eq {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem generic_fiber_index_eq_indicator_sum (A : LocalExpansionData) {k : ℕ} (E : A.B.IntegralSupportData k) {p : A.F × A.F} (hp : E.IsAdapted p) (a : ℝ) :
    A.indexWeight ((E.eval2 p).step a) = ∑ j ∈ Finset.range (2 * E.degree2),
      (Set.Ioc ((E.degree2 : ℝ) - j - 1) (E.degree2 - j)).indicator
        (fun _ => A.indexWeight ((E.sectionSubmodule (j + 1)).map (evalRow p (j + 1)))) a := by
  rw [E.eval_step_eq_map hp]
  simp only [Set.indicator_apply, mem_unit_interval_iff_ceil_eq]
  have hidx : E.stepIndex a = ((E.degree2 : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.stepIndex a = e at hidx ⊢
  by_cases h1 : (E.degree2 : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), SubmoduleModel.Sub.eq_of_isEmpty (E.sectionSubmodule 0) ⊥, SubmoduleModel.Sub.map_bot2,
      A.deg_bot]
  by_cases h2 : ⌈a⌉ ≤ -(E.degree2 : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.eval_sections_eq_top hp (by omega), A.deg_top]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end GenericFiberDegreeSum

open GenericFiberDegreeSum in
theorem generic_fiber_degree_sum : GenericFiberDegreeSum := by
  intro A k E p hp
  rw [LocalExpansionData.D, funext (generic_fiber_index_eq_indicator_sum A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end ArithmeticCore.NumberFields.BoxEstimates.Lengths
