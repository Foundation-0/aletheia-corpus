import AbcConjecture.NumberFields.BinaryForm.NumberField.Assembly

noncomputable section
namespace AbcNumberFields.BinaryForm
open MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.F

namespace DiscDataOf

theorem formEval_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : formEval (map f G) 0 1 = f (formEval G 0 1) := by
  have h : (f ∘ ![(0 : R), 1]) = ![0, 1] := by funext i; fin_cases i <;> simp
  rw [formEval, formEval, eval_map, eval, coe_eval₂Hom, eval₂_comp_left, h, RingHom.comp_id]

theorem logHouse_zero_eq_zero {F : Type} [Field F] [NumberField F] : lh (0 : 𝓞 F) = 0 := by
  simp [lh, house]

end DiscDataOf

open DiscDataOf in
theorem discDataOf : DiscDataOf := by
  intro hAC hAS hRD F _ _ q G B' hq hG hsq h01 hB' hcoef
  obtain ⟨hcoeffG, hmapG⟩ := hAC (𝓞 F) q G hG
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := RingOfIntegers.coe_injective
  have h01' : formEval (map (algebraMap (𝓞 F) F) G) 0 1 ≠ 0 := by
    rw [formEval_map_zero_one]
    exact fun h => h01 (hinj (h.trans (map_zero _).symm))
  obtain ⟨hdeg, hsep⟩ := hAS F q _ (hG.map _) hsq h01'
  rw [hmapG] at hdeg hsep
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hdeg
  refine hRD F q (affinePart G) B' hq hdeg hsep hB' fun i => ?_
  rw [hcoeffG i]
  split_ifs
  · exact hcoef _
  · rw [logHouse_zero_eq_zero]; exact hB'

end AbcNumberFields.BinaryForm
