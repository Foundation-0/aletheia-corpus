import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreStatement

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace HeightEqSum

theorem mem_cell_iff {R j : ℕ} {a : ℝ} : a ∈ Set.Ioc ((R : ℝ) - j - 1) (R - j) ↔ ⌈a⌉ = (R : ℤ) - j := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]
  push_cast
  rfl

theorem deg_step_eq (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) {p : A.F × A.F} (hp : E.Off p) (a : ℝ) :
    A.deg ((E.fib p).step a) = ∑ j ∈ Finset.range (2 * E.RR),
      (Set.Ioc ((E.RR : ℝ) - j - 1) (E.RR - j)).indicator
        (fun _ => A.deg ((E.Gam (j + 1)).map (evRow p (j + 1)))) a := by
  rw [E.fib_step hp]
  simp only [Set.indicator_apply, mem_cell_iff]
  have hidx : E.idx a = ((E.RR : ℤ) - ⌈a⌉ + 1).toNat := rfl
  generalize E.idx a = e at hidx ⊢
  by_cases h1 : (E.RR : ℤ) < ⌈a⌉
  · obtain rfl : e = 0 := by omega
    rw [Finset.sum_eq_zero fun j _ => ite_eq_right (by omega), PP.Sub.eq_of_isEmpty (E.Gam 0) ⊥, PP.Sub.map_bot,
      A.deg_bot]
  by_cases h2 : ⌈a⌉ ≤ -(E.RR : ℤ)
  · rw [Finset.sum_eq_zero fun j hj => ite_eq_right (by simp at hj; omega), E.ev_Gam_top hp (by omega), A.deg_top]
  · obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    rw [Finset.sum_eq_single_of_mem j (by simp; omega) fun i _ hi => ite_eq_right (by omega), ite_eq_left (by omega)]

end HeightEqSum

open HeightEqSum in
theorem heightEqSum : HeightEqSum := by
  intro A k E p hp
  rw [Host.D, funext (deg_step_eq A E hp), integral_finsetSum _ fun j _ =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const measure_Ioc_lt_top.ne)]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, smul_eq_mul]
  norm_num

end AbcNumberFields.DegreeFree.Laws.CurveA
