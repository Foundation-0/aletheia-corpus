import AbcConjecture.NumberFields.AllDegrees.Words.Frame.Statement

noncomputable section
namespace AbcNumberFields.DegreeFree.Words

theorem frameLengths_of (h₁ : FrameToUniform) (h₂ : UniformFree) : FrameLengths := by
  intro p _ _ W n ζ ξ κ σ l ι A A' _ _ _ _ _ _ dep Z w Z' w' x hc hZ hw hZ' hw'
  obtain ⟨E, hE, e₁⟩ := h₁ p W n ζ ξ κ l dep Z w σ x hc hZ hw
  obtain ⟨E', hE', e₂⟩ := h₁ p W n ζ ξ κ l dep Z' w' σ x hc hZ' hw'
  rw [e₁, e₂]
  exact h₂ p W n ζ ξ κ l dep E E' σ x hc hE hE'

end AbcNumberFields.DegreeFree.Words
