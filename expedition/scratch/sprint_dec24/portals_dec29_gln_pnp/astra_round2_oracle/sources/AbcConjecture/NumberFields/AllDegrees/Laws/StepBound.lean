import AbcConjecture.NumberFields.AllDegrees.Laws.SumMeetStatement

open MeasureTheory
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcNumberFields.DegreeFree.Layer

namespace StepBound

theorem step_eq_of_mem_Ioc {A : Host} {y : A.M.F} {R : ℕ} (hl : HarderNarasimhan.IsIntegerLabel y R) (l : ℤ) {a : ℝ}
    (ha : a ∈ Set.Ioc ((l : ℝ) - 1) l) : y.step a = y.step l := by
  rw [hl.1 a, Int.ceil_eq_iff.2 ha]

theorem setIntegral_Ioc {A : Host} {y : A.M.F} {R : ℕ} (hl : HarderNarasimhan.IsIntegerLabel y R) (l : ℤ) :
    ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.deg (y.step a) = -A.deg (y.step l) := by
  rw [setIntegral_congr_fun measurableSet_Ioc fun a ha => by rw [step_eq_of_mem_Ioc hl l ha], setIntegral_const]
  simp

end StepBound

theorem stepBound : StepBound := by
  intro A y R l hy hl
  have hnn : ∀ a, 0 ≤ -A.deg (y.step a) := fun a => neg_nonneg.2 (A.deg_nonpos (hy.2 a))
  calc -A.deg (y.step l) = ∫ a in Set.Ioc ((l : ℝ) - 1) l, -A.deg (y.step a) := (StepBound.setIntegral_Ioc hl l).symm
    _ ≤ ∫ a, -A.deg (y.step a) := setIntegral_le_integral (A.integrable_deg hy).neg (Filter.Eventually.of_forall hnn)
    _ = A.D y := by rw [Host.D, integral_neg]

end AbcNumberFields.DegreeFree.Laws
