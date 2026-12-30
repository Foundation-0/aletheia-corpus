module

public import AbcConjecture.Foundations.JetTheory.RankTwo.Defs

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.BinaryForms

variable {k k' : Type} [Field k] [Field k'] (φ : k →+* k')

theorem lineDegree_map (f g : k[X]) : lineDegree₂ (f.map φ) (g.map φ) = lineDegree₂ f g := by
  simp [lineDegree₂]

theorem lineVanishingForm_map (l : OnePoint k) (f g : k[X]) : lineVanishingForm (l.map φ) (f.map φ) (g.map φ) = (lineVanishingForm l f g).map φ := by
  cases l <;> simp [lineVanishingForm]

theorem ordAt_map (b : OnePoint k) (D : ℕ) (q : k[X]) : ordAt (b.map φ) D (q.map φ) = ordAt b D q := by
  cases b
  · simp [ordAt]
  · exact (eq_rootMultiplicity_map φ.injective _).symm

theorem contact_map (a : ℕ) (b l : OnePoint k) (f g : k[X]) :
    contact a (b.map φ) (l.map φ) (f.map φ) (g.map φ) = contact a b l f g := by
  by_cases h₀ : lineVanishingForm l f g = 0 <;> simp [contact, lineDegree_map, lineVanishingForm_map, ordAt_map, h₀]

theorem ratio_map (x y : k) : ratio (φ x) (φ y) = (ratio x y).map φ := by
  by_cases hx : x = 0 <;> simp [ratio, hx]

theorem lineVal_map (f g : k[X]) (s : OnePoint k) :
    lineVal (f.map φ) (g.map φ) (s.map φ) = (lineVal f g s).map φ := by
  cases s <;> simp [lineVal, lineDegree_map, ratio_map]

end AbcFoundations.JetTheory.BinaryForms
