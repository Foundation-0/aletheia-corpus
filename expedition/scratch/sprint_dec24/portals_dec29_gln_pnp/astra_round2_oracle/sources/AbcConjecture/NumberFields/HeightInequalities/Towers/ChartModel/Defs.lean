module
public import AbcConjecture.NumberFields.TorusDescent.PlaceClasses

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Gate
open MvPolynomial AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.TorusTowers

def Inherits (g : ℕ) {ι K S : Type} [CommRing K] [CommRing S] (y : ι → K) (w : ι → S) : Prop :=
  ∀ h : MvPolynomial ι ℤ, Bounded g h → aeval y h = 0 → aeval w h = 0

abbrev Slot (ι : Type) (s s' r' : ℕ) : Type := ι ⊕ ι × Fin s ⊕ ι × Fin s' ⊕ ι × Fin r'

def slot {ι S : Type} {s s' r' : ℕ} (z : Columns ι s s' r' S) : Slot ι s s' r' → S
  | .inl l => z.x l
  | .inr (.inl (l, a)) => z.V l a
  | .inr (.inr (.inl (l, a))) => z.A l a
  | .inr (.inr (.inr (l, a))) => z.ν l a

def genericColumns (ι : Type) (s s' r' : ℕ) : Columns ι s s' r' (MvPolynomial (Slot ι s s' r') ℤ) :=
  ⟨fun l => X (.inl l), fun l a => X (.inr (.inl (l, a))), fun l a => X (.inr (.inr (.inl (l, a)))),
    fun l a => X (.inr (.inr (.inr (l, a))))⟩

def chartCount (N s' W : ℕ) : ℕ := 6 * (2 * W + 1) ^ N * (N + 1) ^ (N + s' + 1)

def chartSize (N W D l' : ℕ) : ℕ := (N + 2) * (W + N + 2) * (D + l' + 2)

def tangentSize (N g : ℕ) : ℕ := (N + 1) * (2 * g + N + 2)

def chartTransferSize (N g W D l' : ℕ) : ℕ := 4 * (chartSize N W D l' + tangentSize N g + N * N + 4)

end AbcNumberFields.Extra.Towers.Gate
