import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.OneRowModulusStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcNumberFields.DegreeFree

theorem modulusLawOf_from (digits : WittDigits) (means : FreshMeanBound) (leaf : LeafModulusOf)
    (oneRow : OneRowModulusFrom) (reduce : ModulusReduceOf) : ModulusLawOf := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (oneRow lim digits means leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end AbcNumberFields.DegreeFree.Continued.Frames
