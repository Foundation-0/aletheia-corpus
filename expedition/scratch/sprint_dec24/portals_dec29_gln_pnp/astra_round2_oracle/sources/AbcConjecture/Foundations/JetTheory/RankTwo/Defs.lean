module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

section Lines
variable {k : Type} [Field k] {ι : Type}
def lineDegree₂ (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def lineVanishingForm (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def ordAt (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ := b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def contact (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if lineVanishingForm l f g = 0 then a else min (a : ℤ) (2 * ordAt b (lineDegree₂ f g) (lineVanishingForm l f g) - a)
def gapAt (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, contact (a v) (b v) (l v) f g - 2 * lineDegree₂ f g
def lineGap (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := gapAt a N id id f g
open Classical in
def ratio (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def lineVal (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (ratio (f.coeff (lineDegree₂ f g)) (g.coeff (lineDegree₂ f g))) fun v => ratio (f.eval v) (g.eval v)
def IsBest (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → lineGap a N f' g' ≤ lineGap a N f g
end Lines

section Split
variable {k : Type} [Field k] {ι : Type}
def IsSec (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧ ∀ v ∈ N, lineVanishingForm (l v) x y = 0 ∨ 2 * n v ≤ ordAt (b v) D (lineVanishingForm (l v) x y)
def nodePoly (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ := 2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def NodesZeroTwoThree (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end AbcFoundations.JetTheory
