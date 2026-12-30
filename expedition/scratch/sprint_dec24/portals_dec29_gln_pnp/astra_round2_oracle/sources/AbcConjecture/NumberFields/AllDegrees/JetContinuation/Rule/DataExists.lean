import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.WittJets

theorem ruleDataExists : RuleDataExists := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.exists_inverseDoubleCosetSystem hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.p7; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end AbcNumberFields.DegreeFree.Continued
