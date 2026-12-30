import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws.Unimodular
import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.OperatorLaws.StablePoint

namespace AbcNumberFields.DegreeFree

theorem operatorLawsOf : OperatorLawsOf := fun _ _ _ _ _ _ h =>
  ⟨fun ℓ _ _ _ _ t X Y => h.rel_op_le ℓ t X Y, fun ℓ _ _ _ t t' S n htt hn => h.bAt_map ℓ t t' S n htt hn,
    fun ℓ y hy => h.isStable_nu ℓ y hy⟩

end AbcNumberFields.DegreeFree
