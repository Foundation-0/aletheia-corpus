import AbcConjecture.NumberFields.FieldSide.Statements

noncomputable section
namespace AbcNumberFields.F
open NumberField Height

theorem heightLaws : HeightLaws := by
  intro F _ _ y
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have tw : ((totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h1 : logHeight₁ (y + 1) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_add_le y (1 : F)
    rw [logHeight₁_one, tw] at this
    linarith
  have h2 : logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, tw] at this
    rw [e]
    linarith
  have h3 : logHeight₁ (2 * y) ≤ Module.finrank ℚ F * Real.log 2 + logHeight₁ y := by
    have := logHeight₁_mul_le (2 : F) y
    linarith
  have key : ∀ a b : ℝ, a ≤ Module.finrank ℚ F * Real.log 2 + b →
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    intro a b hab
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  refine ⟨key _ _ h1, key _ _ h3, ?_, ?_, ?_⟩
  · unfold AbcVojtaHyperbolicity.ht
    rw [logHeight₁_inv]
  · unfold AbcVojtaHyperbolicity.ht
    rw [logHeight₁_pow]
    push_cast
    ring
  · unfold AbcVojtaHyperbolicity.ht
    rw [logHeight₁_neg]

end AbcNumberFields.F
