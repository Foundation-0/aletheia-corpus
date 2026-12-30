import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace MapBar

theorem renameLetters_universalPoint_coeff_zero (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (l : ι) :
    renameLetters K n f ((uni p (fun _ : ι => n) K l).coeff 0) = (uni p (fun _ : ι' => n) K (f l)).coeff 0 := by
  simp only [uni, WittVector.coeff_mk]
  split_ifs with h
  · exact rename_X _ _
  · exact map_zero _

end MapBar

theorem mapOBar : MapOBar := by
  intro p _ K _ ι ι' n f l
  rw [bar, bar, aeval_X, aeval_X, map_pow, MapBar.renameLetters_universalPoint_coeff_zero]

end AbcNumberFields.DegreeFree.Homog.Balance
