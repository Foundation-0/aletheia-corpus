import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Factors

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.BlockLift MvPolynomial

theorem evFac : EvFac := by
  intro p _ ι _ _ dep c A _ hp z l i x
  rw [map_fac, Algebra.algebraMap_self, RingHom.id_apply]
  refine truncArtinHassePairing_congr (fun k hk => ?_) x
  rw [WittVector.map_coeff, coeff_frob_uni hp l i hk, RingHom.coe_coe, map_pow, ev_X, frobIter,
    coeff_iterate_frobenius hp]
  rfl

end AbcNumberFields.DegreeFree.Words.Chars
