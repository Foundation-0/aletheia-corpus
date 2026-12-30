import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

theorem mapOEv : MapOEv := by
  intro p _ K _ S _ _ ι ι' n f z G
  exact (aeval_rename _ _ G).trans rfl

end AbcNumberFields.DegreeFree.Homog.Balance
