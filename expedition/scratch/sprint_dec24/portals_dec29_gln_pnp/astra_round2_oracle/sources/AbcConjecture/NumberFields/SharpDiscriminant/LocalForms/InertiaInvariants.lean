module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.ProductFormulas

@[expose] public section

noncomputable section
namespace AbcNumberFields.SharpDiscriminant.Forms
open AbcNumberFields.SharpDiscriminant.Core NumberField

def FixInt : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : FinitePrime₂ L) (q : ℕ) (y : L),
  Over w q → (∀ h, Inert w h → h y = y) → ∃ n : ℤ, normalisedOrderAt w q y = n

end AbcNumberFields.SharpDiscriminant.Forms
