module
public import AbcConjecture.NumberFields.ThetaHeights.Cartier.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open KaehlerDifferential

private def generatorsIn {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    Fin g → IntermediateField.adjoin k (Set.range x) :=
  fun j => ⟨x j, IntermediateField.subset_adjoin k _ ⟨j, rfl⟩⟩

private lemma adjoin_generatorsIn {k K : Type} [Field k] [Field K] [Algebra k K] {g : ℕ}
    (x : Fin g → K) :
    IntermediateField.adjoin k (Set.range (generatorsIn (k := k) x)) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

private lemma algebraicIndependent_generatorsIn {k K : Type} [Field k] [Field K] [Algebra k K]
    {g : ℕ} {x : Fin g → K} (hx : AlgebraicIndependent k x) :
    AlgebraicIndependent k (generatorsIn (k := k) x) :=
  AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range x)).val hx

theorem kaehlerBasisOf_holds : KaehlerBasisOf := by
  intro hT hS k K _ _ _ g x hx
  obtain ⟨hB, hsep⟩ := hx
  have hE := hT k (IntermediateField.adjoin k (Set.range x)) g (generatorsIn x)
    (algebraicIndependent_generatorsIn hB.1) (adjoin_generatorsIn x)
  exact hS k (IntermediateField.adjoin k (Set.range x)) K g (generatorsIn x) hE.1 hE.2

end AbcNumberFields.ThetaHeights
