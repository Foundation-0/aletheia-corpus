import AbcConjecture.NumberFields.AllDegrees.Words.Correspondence.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcNumberFields.DegreeFree

namespace PreimageExists

theorem frobenius_surjective (p : ℕ) [Fact p.Prime] :
    Function.Surjective (WittVector.frobenius : Witt p → Witt p) := by
  have h := (WittVector.frobeniusEquiv p (AbcFoundations.JetTheory.Kb p)).surjective
  rwa [WittVector.frobeniusEquiv_apply] at h

end PreimageExists

theorem preimageExists : PreimageExists := by
  intro ι _ _ dep p _ D y
  have h : ∀ β : AbcFoundations.WittJets.WittPolynomials.Var dep, ∃ x : Witt p,
      (WittVector.frobenius)^[D + β.1.2] x = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1) :=
    fun β => (PreimageExists.frobenius_surjective p).iterate _ _
  choose x hx using h
  exact ⟨x, hx⟩

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
