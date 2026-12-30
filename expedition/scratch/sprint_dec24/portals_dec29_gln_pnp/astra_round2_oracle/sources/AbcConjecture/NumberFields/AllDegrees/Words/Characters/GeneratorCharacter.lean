import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions MvPolynomial

private theorem map_frobIter {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] [CharP S p]
    [CharP S' p] (f : S →+* S') (i : ℕ) (ξ : WittVector p S) :
    WittVector.map f (frobIter p i ξ) = frobIter p i (WittVector.map f ξ) := by
  ext k
  rw [WittVector.map_coeff, frobIter, frobIter, coeff_frob_iterate, coeff_frob_iterate, map_pow,
    WittVector.map_coeff]

theorem genCharacter (h : EvFac) : GenCharacter := by
  intro p _ ι _ _ dep c K _ _ A _ _ ν M hc hν hM y
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  have hp : (p : A) = 0 := CharP.cast_eq_zero A p
  simp only [map_prod, h p dep c A hp]
  rw [← prod_var (fun l i => truncArtinHassePairing c (dep l) (frobIter p i (Pt.map (algebraMap K A) y l)) (ν l i))
    (fun l i hi => by rw [hν l i hi, truncArtinHassePairing_apply_zero hc]) hM, character, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_truncArtinHassePairing c _ (gen dep K ν : O K dep →+* A) _ _).trans ?_
  have hC : ((gen dep K ν : O K dep →+* A).comp (C : K →+* O K dep)) = algebraMap K A :=
    RingHom.ext fun a => aeval_C _ a
  have hm : ∀ ξ : WittVector p K, WittVector.map (gen dep K ν : O K dep →+* A) (WittVector.map C ξ) =
      WittVector.map (algebraMap K A) ξ := fun ξ => by
    ext k
    rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff, ← hC, RingHom.comp_apply]
  rw [hm, map_frobIter, RingHom.coe_coe, gen_X]
  rfl

end AbcNumberFields.DegreeFree.Words.Chars
