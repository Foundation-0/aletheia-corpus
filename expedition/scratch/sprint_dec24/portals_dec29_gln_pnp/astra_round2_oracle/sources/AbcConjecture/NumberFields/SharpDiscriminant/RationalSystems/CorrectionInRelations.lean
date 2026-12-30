module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.RetractionStatements

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

theorem correctionRelOf : CorrectionRelOf := by
  intro hInv hRel hIso p _ K _ _ n α β den num c hden hnum l j hj
  have hD : ∀ j < n, (denWitt p K n (β := β) den).coeff j ∈
      weightedDegreeLE p _ K (1 : α ⊕ β → ℝ) ((c : ℝ) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) := by
    intro j hj
    have h := (hRel p K n α β den num c 1 1 hden hnum zero_le_one
      (fun _ => ⟨zero_le_one, le_rfl⟩) j hj).1
    rwa [one_mul] at h
  have hZ := fun j hj => (hInv p K n (α ⊕ β) 1 c (denWitt p K n (β := β) den) hD j hj).2
  exact hIso p K n (α ⊕ β) β (rel p K n den num) l (-invClear n (denWitt p K n (β := β) den)) 1
    (((n : ℝ) - 1) * c) hZ j hj

end AbcNumberFields.SharpDiscriminant.RationalSystems
