module

public import AbcConjecture.Foundations.Places.ArithmeticData
public import AbcConjecture.Foundations.HarderNarasimhan.Defs
import AbcConjecture.Foundations.HarderNarasimhan.Additivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem Arith.fib_eq_box_fib_of_disjoint (A : Arith) {k} (E E' E'' : HarderNarasimhan.Data A.M k) (I I' : Finset Name) (hI : Disjoint I I')
    (h : ∀ v a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) Unit ((E.z v).step a))
    (h' : ∀ v a, PP.Word (stepsOn LeveledPartitionParty.Plus A.F I') Unit ((E'.z v).step a))
    (hg : E'.g = E.g ∧ E''.g = E.g) (hz : ∀ v, E''.z v = E.z v ⊞₂ E'.z v) (p : ℚ × ℚ) (hp : p ≠ 0) :
    (E''.h A.mass).fib p = (E.h A.mass).fib p ⊞₂ (E'.h A.mass).fib p :=
  HarderNarasimhan.add (fun S T hS hT => A.prod I I' hI S T hS hT) E E' E'' h h' hg hz p hp

end AbcFoundations
