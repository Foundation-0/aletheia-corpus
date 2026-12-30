import ZilberPink.Siegel.GaloisAction.MarkingsExistence
import ZilberPink.Siegel.AlgebraicityStatements
import ZilberPink.Siegel.ThetaHeightComparison.Defs
set_option autoImplicit false

namespace SiegelZilberPink.ThetaGaloisAction

theorem galoisMarkingExists_of_thetaPointConjugation (l1 : L1) (l2 : L2) (hB : ThetaBaseExists) (hC : ThetaPointConjugation) : GaloisMarkingExists := gal1 l1 l2 hB hC
theorem galoisMarkingSymplecticCompat_of_lemmas (l1 : L1) (l2 : L2) : GaloisMarkingSymplecticCompat := galoisMarkingSymplecticCompat_holds_of_lemmas l1 l2
theorem galoisMarkingInverse_of_lemma (l1 : L1) : GaloisMarkingInverse := gal3 l1
theorem galoisMarkingComposition_of_lemmas (l1 : L1) (l2 : L2) : GaloisMarkingComposition := galoisMarkingComposition_holds_of_lemmas l1 l2
theorem galoisMarkingTransfer_of_markingExists (l1 : L1) (l2 : L2) (h : GaloisMarkingExists) : GaloisMarkingTransfer := fun _ _ τ τ' u hm N hN τ₁ h₁ =>
  exists_marking_congruent_mod l1 l2 h τ τ' u hm N hN τ₁ h₁
theorem thetaCharacteristicShift_holds : ThetaCharacteristicShift := fun _ => ⟨th_shift, th_levels⟩

end SiegelZilberPink.ThetaGaloisAction
