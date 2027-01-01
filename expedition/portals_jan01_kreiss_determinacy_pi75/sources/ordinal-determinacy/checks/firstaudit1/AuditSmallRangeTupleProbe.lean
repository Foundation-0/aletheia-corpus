import SmallRange.RealTuple

open ZFSet UniversalDet Search.Code Measure TA Boundary Foundations
open VerificationMaster.SmallRange.Prefix

variable {D H X G J : Z}

/- Verification only. -/

example : OrdinalDefinition.Code tupleOp := tuple_code

example (d : ModelsZF D) (h : X ∈ D)
    (q : ∀ s ∈ X, s ∈ D ∧ ∃ n ∈ omegaZ, IsFunc n (powers D omegaZ) s) :
    ∃ F ∈ D, (tupleOp D omegaZ (powers D omegaZ) X X F ∧
      ∀ e ∈ D, tupleOp D omegaZ (powers D omegaZ) X X e → e = F) ∧
      IsFunc X (powers D omegaZ) F ∧
      (∀ x ∈ X, ev F x ∈ powers D omegaZ) ∧
      ∀ x ∈ X, ∀ y ∈ X, ev F x = ev F y → x = y :=
  tuple_injection d h q

example (d : ModelsZF D) (h : ModelsZF H) (a : X ∈ D) (b : X ∈ H)
    (g : tupleOp D omegaZ (powers D omegaZ) X X G)
    (j : tupleOp H omegaZ (powers H omegaZ) X X J) : G = J :=
  tuple_absolute d h a b g j

#check @tuple_code
#check @tuple_injection
#check @tuple_absolute
#print axioms VerificationMaster.SmallRange.Prefix.tuple_code
#print axioms VerificationMaster.SmallRange.Prefix.tuple_injection
#print axioms VerificationMaster.SmallRange.Prefix.tuple_absolute
