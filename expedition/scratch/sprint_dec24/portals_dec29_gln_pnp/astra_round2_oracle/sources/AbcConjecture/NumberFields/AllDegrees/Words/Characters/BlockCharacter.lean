import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement
import AbcConjecture.Foundations.WittJets.WittPolynomials.BlockLift.Blocks
import AbcConjecture.Foundations.WittJets.WittPolynomials.CharacterFactors.FrobeniusExpansion

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.BlockLift MvPolynomial

namespace EvChrAt

private theorem map_frobIter {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (hS : (p : S) = 0) (hS' : (p : S') = 0) (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (frobIter p i ξ) = frobIter p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, frobIter, frobIter, CharacterFactors.coeff_frobenius_iterate hS,
    CharacterFactors.coeff_frobenius_iterate hS', map_pow, WittVector.map_coeff]

private theorem frobIter_cancel {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    {a b e : ℕ} {ξ η : WittVector p K} (h : frobIter p (a + e) ξ = frobIter p (b + e) η) :
    frobIter p a ξ = frobIter p b η := by
  refine ((WittVector.frobenius_bijective p K).injective.iterate e) ?_
  simpa only [frobIter, ← Function.iterate_add_apply, add_comm e] using h

end EvChrAt

open EvChrAt in
theorem evChrAt (h : EvFac) : EvChrAt := by
  intro p _ ι _ _ dep c K _ _ _ A _ _ F D n hB hc y x hxy
  rw [chr, map_prod, pairs, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun β _ => ?_
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hj : β.1.2 < dep β.1.1 := β.2
  have e : β.1.2 - (β.1.2 + 1 - 1 - k) = k := by omega
  rw [h p dep c A (p_eq_zero K), e, truncArtinHassePairing_eq_of_pow_eq_zero hc.zero β.2 _ (hB.nil β _), Pt.map,
    ← map_frobIter _ (CharP.cast_eq_zero K p) (p_eq_zero K)]
  congr 2
  refine frobIter_cancel (e := β.1.2 - k) ?_
  rw [show dep β.1.1 - 1 - (β.1.2 + 1 - 1 - k) + (β.1.2 - k) = dep β.1.1 - 1 by omega,
    show D + k + (β.1.2 - k) = D + β.1.2 by omega]
  exact (hxy β).symm

end AbcNumberFields.DegreeFree.Words.Chars
