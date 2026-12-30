import AbcConjecture.NumberFields.AllDegrees.SingleScale.Laws

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

def LengthBound : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (a : A.O) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.lenOff q a U U' ∧ A.B.lenOff q a U U' ≤ logNorm a * ValLat.rel U U'

def LengthTriangle : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (a : A.O) (U U' U'' : A.M.Sub Unit), a ≠ 0 →
    A.B.lenOff q a U U'' ≤ A.B.lenOff q a U U' + A.B.lenOff q a U' U''

def LengthIndex : Prop :=
  ∀ (A : Host) (q : Nat.Primes) (a : A.O) (U U' V : A.M.Sub Unit), a ≠ 0 → A.Word U → A.Word U' →
    A.B.lenOff q a (U ⊔ U') V ≤ A.B.lenOff q a U V + A.B.lenOff q a U' V + A.B.iotaOff q U U' ∧
    A.B.lenOff q a V (U ⊓ U') ≤ A.B.lenOff q a V U + A.B.lenOff q a V U' + A.B.iotaOff q U U' ∧
    depthOff q a * ValLat.rel U U' - A.B.lenOff q a U U' ≤ A.B.iotaOff q U U'

end AbcNumberFields.DegreeFree.Laws
