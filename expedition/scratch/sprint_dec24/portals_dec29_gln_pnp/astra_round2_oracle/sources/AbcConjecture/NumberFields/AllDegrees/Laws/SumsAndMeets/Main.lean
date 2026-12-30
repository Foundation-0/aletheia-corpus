import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement

namespace AbcNumberFields.DegreeFree.Laws.Box

theorem boxLaw_of (sum : BoxLawSum) (red : RedBoxLaw) : BoxLaw :=
  fun A y z R hR fy fz hy hz => ⟨sum A y z R hR fy fz hy hz, (red A y z R hR fy fz hy hz).1,
    (red A y z R hR fy fz hy hz).2⟩

end AbcNumberFields.DegreeFree.Laws.Box
