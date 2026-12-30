import AbcConjecture.NumberFields.GridTemplates.Templates
import AbcConjecture.NumberFields.TripleExponential.Main

namespace AbcNumberFields.BlockC.Gridded

@[reducible] def smallSize (a : ℕ) : Size where
  sz := Three.templateSize a
  big k := by
    have h : (2 * k + 2) ^ 8 ≤ Three.templateSize a k :=
      Nat.pow_le_pow_right (by omega) (by have : 0 < (a + 1) ^ 4 := by positivity
                                          omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 := (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  grid d n M := min (Elimination.gridBound d n M) (gridSizeBound d n M)
  grid_le _ _ _ := min_le_right _ _

def LargeOf : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a →
  Fintype.card κ ≤ a → Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → @Large (smallSize a) ι κ φ _ _ _ n s k

end AbcNumberFields.BlockC.Gridded
