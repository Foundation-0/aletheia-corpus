import AbcConjecture.NumberFields.AllDegrees.Laws.FibreInequalities.TorsionStatement

open MeasureTheory
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveB
open AbcFoundations AbcNumberFields.DegreeFree.Layer

namespace HeightAsSum

theorem mem_Ioc_iff_ceil_eq (a : ℝ) (i : ℤ) : a ∈ Set.Ioc ((i : ℝ) - 1) i ↔ ⌈a⌉ = i := by
  rw [Int.ceil_eq_iff, Set.mem_Ioc]

theorem deg_step_of_notMem {A : Host} {y : A.M.F} {R : ℕ} (hl : HarderNarasimhan.IsIntegerLabel y R) {n : ℤ}
    (hn : n ∉ Finset.Ioc (-(R : ℤ)) R) : A.deg (y.step n) = 0 := by
  rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hn
  rcases hn with hn | hn
  · have h : y.step n = ⊤ := top_le_iff.1 (hl.2.1 ▸ y.anti (by exact_mod_cast hn))
    rw [h, Host.deg_top]
  · have h : y.step n = ⊥ := le_bot_iff.1 (hl.2.2 ▸ y.anti (by exact_mod_cast hn))
    rw [h, Host.deg_bot]

theorem deg_step_eq_sum {A : Host} {y : A.M.F} {R : ℕ} (hl : HarderNarasimhan.IsIntegerLabel y R) (a : ℝ) :
    A.deg (y.step a) = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.deg (y.step i)) a := by
  simp only [Set.indicator_apply, mem_Ioc_iff_ceil_eq, Finset.sum_ite_eq]
  rw [hl.1 a]
  split_ifs with h
  · rfl
  · exact deg_step_of_notMem hl h

theorem integral_indicator_Ioc (i : ℤ) (c : ℝ) :
    ∫ a, (Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => c) a = c := by
  rw [integral_indicator_const c measurableSet_Ioc, measureReal_def, Real.volume_Ioc]
  simp

end HeightAsSum

theorem heightAsSum : HeightAsSum := by
  intro A y R _ hl
  have hint : ∀ i ∈ Finset.Ioc (-(R : ℤ)) R,
      Integrable ((Set.Ioc ((i : ℝ) - 1) i).indicator (fun _ => A.deg (y.step i))) :=
    fun i _ => (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  rw [Host.D, funext (HeightAsSum.deg_step_eq_sum hl), integral_finsetSum _ hint]
  simp only [HeightAsSum.integral_indicator_Ioc]

end AbcNumberFields.DegreeFree.Laws.CurveB
