module
public import AbcConjecture.NumberFields.Vojta.StrongLangVojta.ExplicitBounds.Defs

@[expose] public section

namespace AbcNumberFields.V.Bounded.ExplicitBounds

open AbcVojtaHyperbolicity NumberField Height Module AbcNumberFields.V.EffectiveHeightInequalities

def SectionBoundGood : Prop :=
  BoundLaws → ∀ G : ℕ → ℕ, Good G → Good (sectionBound G) ∧ ∀ b, G b ≤ sectionBound G b

def VojtaWithMono : Prop :=
  ∀ G H : ℕ → ℕ, (∀ b, G b ≤ H b) → VojtaWith G (atSum G) → VojtaWith H (atSum H)

def RootHeightOf : Prop := Lang.RootHeightOf

def HeightOfSectionsOf : Prop := Lang.HeightOfSectionsOf

def LangWithOf : Prop := Lang.LangWithOf

end AbcNumberFields.V.Bounded.ExplicitBounds
