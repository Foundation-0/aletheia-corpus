import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions MvPolynomial

theorem characterConst : CharacterConst := by
  intro p _ ι _ dep c K _ y hc
  rw [character, map_prod]
  exact Finset.prod_eq_one fun β _ => by rw [map_truncArtinHassePairing, constantCoeff_X, truncArtinHassePairing_apply_zero hc]

end AbcNumberFields.DegreeFree.Words.Chars
