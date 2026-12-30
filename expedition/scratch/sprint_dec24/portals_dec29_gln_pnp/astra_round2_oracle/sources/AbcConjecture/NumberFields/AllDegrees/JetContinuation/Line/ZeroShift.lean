import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Line.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.WittJets

theorem nearZeroEq : NearZeroEq := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end AbcNumberFields.DegreeFree.Continued.Line
