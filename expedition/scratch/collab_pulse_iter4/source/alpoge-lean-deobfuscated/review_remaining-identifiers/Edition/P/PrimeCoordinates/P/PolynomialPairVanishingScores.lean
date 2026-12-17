/- Reading edition
Defines degrees, pencil target polynomials, projective vanishing orders and local and
total pair scores for pairs of polynomials. It also defines optimality, vanishing
conditions, a product of root powers and integer weights.
-/

module

public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section lineFamilyEstimates
variable {k : Type} [Field k] {ι : Type}
def pairDegree (f g : k[X]) : ℕ := max f.natDegree g.natDegree
def targetPolynomial (l : OnePoint k) (f g : k[X]) : k[X] := l.elim f fun v => g - C v * f
def projectiveVanishingOrder (b : OnePoint k) (D : ℕ) (q : k[X]) : ℕ :=
  b.elim (D - q.natDegree) fun v => rootMultiplicity v q
open Classical in
def localPairScore (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℤ :=
  if targetPolynomial l f g = 0 then a else min (a : ℤ) (2 * projectiveVanishingOrder b (pairDegree f g) (targetPolynomial l f g) - a)
def pairScore (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℤ :=
  ∑ v ∈ N, localPairScore (a v) (b v) (l v) f g - 2 * pairDegree f g
def diagonalPairScore (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : ℤ := pairScore a N id id f g
open Classical in
def projectiveRatio (x y : k) : OnePoint k := if x = 0 then OnePoint.infty else ((y / x : k) : OnePoint k)
def projectivePairEval (f g : k[X]) (s : OnePoint k) : OnePoint k :=
  s.elim (projectiveRatio (f.coeff (pairDegree f g)) (g.coeff (pairDegree f g))) fun v => projectiveRatio (f.eval v) (g.eval v)
def IsMaximizingPair (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) : Prop :=
  IsCoprime f g ∧ ∀ f' g', IsCoprime f' g' → diagonalPairScore a N f' g' ≤ diagonalPairScore a N f g
end lineFamilyEstimates

section Split
variable {k : Type} [Field k] {ι : Type}
def SatisfiesJetConstraints (n : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (D : ℕ) (x y : k[X]) : Prop :=
  x.natDegree ≤ D ∧ y.natDegree ≤ D ∧
    ∀ v ∈ N, targetPolynomial (l v) x y = 0 ∨ 2 * n v ≤ projectiveVanishingOrder (b v) D (targetPolynomial (l v) x y)
def finiteVanishingProduct (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint k) : k[X] :=
  ∏ v ∈ N, (b v).elim 1 fun c => (X - C c) ^ (2 * n v)
end Split
def wt (p : ℕ) (ω : OnePoint (ZMod p) → ℝ≥0) (e : ℕ) (v : OnePoint (ZMod p)) : ℕ :=
  2 * ⌊(p : ℝ≥0) ^ e * ω v / 2⌋₊
def zeroTwoThreePoints (p : ℕ) : Finset (OnePoint (ZMod p)) :=
  ({0, 2, 3} : Finset (ZMod p)).map ⟨(↑), OnePoint.coe_injective⟩
end AuxiliaryTheory.PrimeCoordinates
