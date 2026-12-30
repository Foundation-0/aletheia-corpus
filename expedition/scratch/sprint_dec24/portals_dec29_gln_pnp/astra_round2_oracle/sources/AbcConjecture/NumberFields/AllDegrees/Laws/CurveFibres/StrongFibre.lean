import AbcConjecture.NumberFields.AllDegrees.Laws.CurveFibres.ReductionStatement
import AbcConjecture.Foundations.HarderNarasimhan.FiberLaws
import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

namespace StrongFiberEq

theorem pt_residuePoint {A : Host} (π : A.FieldPair) (s : A.O) : pt (residuePoint (π.2 s)) = (Pair.res π s, 1) := by
  simp [residuePoint, pt, Pair.res, WittVector.constantCoeff_apply]

end StrongFiberEq

open StrongFiberEq in
theorem strongFiberEq : StrongFiberEq := by
  intro A k R H N z C π E' s hred hinj hoff
  have inj : Function.Injective (fun v => ptK (N v : ZMod π.1)) :=
    Heights.FiberClasses.primeFieldPoint_injective.comp hinj
  unfold hS
  rw [JetTheory.hInf_eq_fib π.1 _ _ _ E' (fun v => ptK (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), pt_residuePoint, E'.hnCurve_fiber_of_off hoff]
  · simp [HarderNarasimhan.Data.lin, hred.1 v, C.gz v, intCastMatrix₂, ptK, pt]
  · rw [inj.extend_apply, hred.2.1 v, C.lab v]

end AbcNumberFields.DegreeFree.Laws.CurveA
