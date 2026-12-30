import AbcConjecture.NumberFields.AllDegrees.Laws.CurveStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.CurveA
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcFoundations.HarderNarasimhan

def FiberObject : Prop :=
  ∀ (A : Host) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.Curve k R H N z) (s : A.O), (∀ v, s ≠ N v) →
    A.Fin' (C.fib s) ∧ HarderNarasimhan.IsIntegerLabel (C.fib s) (k * R)

def HeightEqSum : Prop :=
  ∀ (A : Host) {k : ℕ} (E : A.B.IntegerNodeData₂ k) (p : A.F × A.F), E.Off p →
    A.D (E.fib p) = -∑ j ∈ Finset.range (2 * E.RR), A.deg ((E.Gam (j + 1)).map (evRow p (j + 1)))

end AbcNumberFields.DegreeFree.Laws.CurveA
