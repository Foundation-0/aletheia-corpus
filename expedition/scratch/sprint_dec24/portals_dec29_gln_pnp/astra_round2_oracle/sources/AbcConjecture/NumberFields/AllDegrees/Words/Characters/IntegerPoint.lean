import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace CharacterAtInt

theorem frobIter_intCast (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    frobIter p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end CharacterAtInt

theorem characterAtInt : CharacterAtInt := by
  intro p _ ι _ _ dep c K _ z
  unfold character ePt
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [auxiliaryPoint, CharacterAtInt.frobIter_intCast, map_intCast]

end AbcNumberFields.DegreeFree.Words.Chars
