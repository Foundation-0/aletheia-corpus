import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.FibreStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace FiberObject
variable {A : Host} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem off (C : A.Curve k R H N z) {s : A.O} (hs : ∀ v, s ≠ N v) : C.E.Off ((s : A.F), 1) := by
  refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
  have e : C.E.lin v ((s : A.F), 1) = (s : A.F) - (N v : A.F) := by
    simp [HarderNarasimhan.Data.lin, C.E.cast v, C.gz v, intCastMatrix₂, FiberClasses.node, sub_eq_add_neg]
  rw [e, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem fin (C : A.Curve k R H N z) {s : A.O} (hs : ∀ v, s ≠ N v) : A.Fin' (C.fib s) := by
  have hp := off C hs
  rw [Host.Curve.fib, ← C.E.hnCurve_fiber_of_off hp]
  refine ⟨(C.E.finite_range_hnCurve_step.image (·.fib ((s : A.F), 1))).subset
    (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [HarderNarasimhan.Data.hnCurve_fiber_step, C.E.labelWordSubbundle_fib _ hp.1]
  exact PP.Word.map _ (C.E.word_hFam (fun v => (C.E.fin v).2) _ _).1

theorem intLab (C : A.Curve k R H N z) {s : A.O} (hs : ∀ v, s ≠ N v) : HarderNarasimhan.IsIntegerLabel (C.fib s) (k * R) := by
  have hp := off C hs
  have hR : C.E.RR = k * R := by simp [HarderNarasimhan.Data.RR, C.range]
  rw [Host.Curve.fib, ← C.E.hnCurve_fiber_of_off hp, ← hR]
  exact C.E.intLab_fib hp.1

end FiberObject

theorem fiberObject : FiberObject := fun _ _ _ _ _ _ C _ hs => ⟨FiberObject.fin C hs, FiberObject.intLab C hs⟩

end AbcNumberFields.DegreeFree.Laws.CurveA
