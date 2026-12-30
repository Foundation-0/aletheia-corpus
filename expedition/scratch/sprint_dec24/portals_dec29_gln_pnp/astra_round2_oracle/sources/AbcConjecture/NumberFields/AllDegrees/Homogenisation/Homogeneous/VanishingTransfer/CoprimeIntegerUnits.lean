import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.AnnihilationStatement

namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations

theorem castUnit : CastUnit := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (JetTheory.Kb p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end AbcNumberFields.DegreeFree.Homog
