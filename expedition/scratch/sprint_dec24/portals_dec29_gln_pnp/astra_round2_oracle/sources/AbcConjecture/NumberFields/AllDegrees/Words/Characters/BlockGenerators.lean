import AbcConjecture.NumberFields.AllDegrees.Words.Characters.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.Chars
open AbcFoundations.WittJets.WittPolynomials AbcFoundations.WittJets.WittPolynomials.WittDistributions
  AbcFoundations.WittJets.WittPolynomials.BlockLift MvPolynomial

namespace ValAtBlocks

theorem map_frobenius {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S')
    (ξ : WittVector p S) : WittVector.map g (WittVector.frobenius ξ) = WittVector.frobenius (WittVector.map g ξ) := by
  ext n
  simp only [WittVector.map_coeff, WittVector.coeff_frobenius, MvPolynomial.aeval_eq_eval₂Hom]
  rw [← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom, RingHom.ext_int (g.comp (algebraMap ℤ S)) (algebraMap ℤ S')]
  rfl

theorem map_frobIter {p : ℕ} [Fact p.Prime] {S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (i : ℕ)
    (ξ : WittVector p S) : WittVector.map g (frobIter p i ξ) = frobIter p i (WittVector.map g ξ) := by
  induction i generalizing ξ with
  | zero => rfl
  | succ i ih =>
    simp only [frobIter, Function.iterate_succ_apply] at ih ⊢
    rw [ih, map_frobenius]

end ValAtBlocks

theorem valAtBlocks (h : EvFac) : ValAtBlocks := by
  intro p _ ι _ _ dep c K _ _ _ A E _ _ _ _ D t ht f T hc hcut hf hT hcoeff hval
  obtain ⟨M, hM⟩ := Finite.exists_le fun β : Var dep => D + β.1.2 + 1
  obtain ⟨n, h1, h2, h3⟩ := hT.exists_gen hc K M fun I β hI => hf (by
    rw [hcoeff, map_zero, hcut I β ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos (hM β)).trans hI)])
  refine ⟨n, M, ⟨fun β i => ?_, h2, fun β x hx => hf ?_⟩, hM, fun x => ?_⟩
  · refine (Submodule.span_le.2 ?_ : coeffSpanOfDegree p K T _ ≤ _) (h1 β i)
    rintro _ ⟨I, hI, rfl⟩
    exact (mem_fam ht).2 (Submodule.subset_span ⟨I, hI, hcoeff I⟩)
  · have hb : piece p K t (fun w => p ^ (D + β.1.2 + 1) ≤ w β) ≤ ⊥ := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact hcut I β hI
    rw [map_zero]
    exact hb ((mem_fam ht).1 hx)
  · rw [← hval x, h3, map_prod (ev A _ _)]
    refine congrArg f (Finset.prod_congr rfl fun β _ => ?_)
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [h p (blockOrder dep) c A (p_eq_zero K) (Pt.map (algebraMap K A) x) β i (n β i), ValAtBlocks.map_frobIter]
    rfl

end AbcNumberFields.DegreeFree.Words.Chars
