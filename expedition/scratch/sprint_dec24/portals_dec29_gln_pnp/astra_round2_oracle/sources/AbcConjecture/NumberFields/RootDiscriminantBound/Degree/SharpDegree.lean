import AbcConjecture.NumberFields.RootDiscriminantBound.Degree.SharpDegree.Volume

noncomputable section
namespace AbcNumberFields.DegreeFree

theorem sharpDegreeOf : SharpDegreeOf := fun _A d _F _ _ _ω e _B he pw =>
  ⟨SharpDegreeProof.sharpDegreeOver pw.toIsBuiltOn e d he, SharpDegreeProof.volumeLaw_sharpDegreeOver d pw he⟩

end AbcNumberFields.DegreeFree
