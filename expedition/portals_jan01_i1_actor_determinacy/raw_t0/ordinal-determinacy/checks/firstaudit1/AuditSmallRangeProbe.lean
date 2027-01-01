import SmallRange.Trace

open ZFSet UniversalDet Search.Code Search.Code.Small TA Boundary Foundations
open VerificationMaster.SmallRange

example {M K A I U : Z}
    (m : ModelsZFC M)
    (r : ∃ κ : UniversalDet.Ord, K = κ.toZFSet ∧ CardinalIn M κ ∧
      Ordinal.omega0 ≤ κ ∧ Iteration.RegularBound M κ)
    (a : A ∈ M) (s : A ⊆ K) (h : M = Construct.sectionL M ∅ A)
    (u : IsMeasure M I U) :
    ∃ X ∈ U, ∃ b ∈ K, ∃ G ∈ M, UniqueValues G ∧ ∀ x ∈ X, ∃ i ∈ b, pair i x ∈ G :=
  obstruction m r a s h u

example {M A I U : Z} {κ : UniversalDet.Ord}
    (m : ModelsZFC M) (c : CardinalIn M κ)
    (inf : Ordinal.omega0 ≤ κ) (reg : Iteration.RegularBound M κ)
    (a : A ∈ M) (s : A ⊆ κ.toZFSet)
    (h : M = Construct.sectionL M ∅ A) (u : IsMeasure M I U) :
    ∃ X ∈ U, ∃ β < κ, Limit.Packing.Lists M β.toZFSet X :=
  small_support m c inf reg a s h u

example {M A I U : Z} {κ : UniversalDet.Ord}
    (m : ModelsZF M) (a : A ∈ M)
    (c : ChoiceIn (Construct.sectionL M ∅ A))
    (q : CardinalIn (Construct.sectionL M ∅ A) κ)
    (inf : Ordinal.omega0 ≤ κ) (reg : Iteration.RegularBound (Construct.sectionL M ∅ A) κ)
    (s : A ⊆ κ.toZFSet) (u : IsMeasure (Construct.sectionL M ∅ A) I U) :
    ∃ X ∈ U, ∃ β < κ, Limit.Packing.Lists (Construct.sectionL M ∅ A) β.toZFSet X :=
  section_support m a c q inf reg s u

example {M K A I U : Z}
    (m : ModelsZF M) (t : Theta M K) (r : Regular M K)
    (o : I.IsOrdinal) (u : IsMeasure M I U) (a : A ∈ M) (s : A ⊆ K)
    (c : ChoiceIn (Construct.sectionL M ∅ A))
    (h : U ∩ Construct.sectionL M ∅ A ∈ Construct.sectionL M ∅ A) :
    ∃ X ∈ U, ImageOf M (Cantor M) X :=
  carried_of_trace m t r o u a s c h

#print axioms VerificationMaster.SmallRange.obstruction
#print axioms VerificationMaster.SmallRange.small_support
#print axioms VerificationMaster.SmallRange.section_support
#print axioms VerificationMaster.SmallRange.carried_of_trace

