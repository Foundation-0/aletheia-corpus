module
public import AbcConjecture.NumberFields.TorusDescent.SymbolSlopeBound

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols
open Polynomial NumberField AbcNumberFields.TorusTowers AbcNumberFields.SharpDiscriminant.StateDescentLemmas

def AbsExtension : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ), IsNonarchimedean w →
  ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L) (w' : AbsoluteValue L ℝ),
    IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def SlopeBoundsFrom : Prop :=
  SymbolSizes → ArcRoots → RootDerivative → RootDerivativeTame → AbsExtension → SlopeBounds

theorem slopeBoundsOf (hE : AbsExtension) (hB : SlopeBoundsFrom) : SlopeBoundsOf :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end AbcNumberFields.Extra.Towers.Symbols
