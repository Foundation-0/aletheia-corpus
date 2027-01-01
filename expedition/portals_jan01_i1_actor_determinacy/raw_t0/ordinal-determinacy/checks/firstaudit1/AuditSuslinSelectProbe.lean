import SuslinSelect.Fixed

namespace VerificationMaster.SuslinSelect
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Literature.Pullback Classical
variable {D I K U P A B C H X Y R S T G F x y z b c a p q r s t i j k n u v w : Z}
set_option maxHeartbeats 1600000
variable {J : Z}

example (m : ModelsZF D) (d : DensePairs D U P) : Pullback.Uniform D U P := uniform m d

example (m : ModelsZF D) (ad : AD D) (o : J.IsOrdinal)
    (u : IsMeasure D I U) (hp : P ∈ D) (p : IsFunc (Cantor D) J P)
    (r : ∃ K T, Closed D K T ∧ ∀ x ∈ Cantor D, ∀ y ∈ Cantor D,
      ev P x ∈ ev P y ↔ Projection D K T x y) :
    Pullback.Uniform D U P := uniform_of_rank m ad o u hp p r

example (d : Bound D K) (ad : AD D) (o : J.IsOrdinal)
    (u : IsMeasure D I U) (hp : P ∈ D) (p : IsFunc (Cantor D) J P)
    (q : Represented D K fun x y => ev P x ∈ ev P y) :
    ∀ A ∈ pos D U P, ∃ B ∈ pos D U P, B ⊆ A ∧ ∃ T, Closed D K T ∧
      ∀ x ∈ Cantor D, x ∈ B ↔ Projection D K T x x :=
  (fixed_of_rank d ad o u hp p q).sets d.zf

#print axioms VerificationMaster.SuslinSelect.uniform
#print axioms VerificationMaster.SuslinSelect.uniform_of_rank
#print axioms VerificationMaster.SuslinSelect.FixedPairs.sets

end
end VerificationMaster.SuslinSelect
