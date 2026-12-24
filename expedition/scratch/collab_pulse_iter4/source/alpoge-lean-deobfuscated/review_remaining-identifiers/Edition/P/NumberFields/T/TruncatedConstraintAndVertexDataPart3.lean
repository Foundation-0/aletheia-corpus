/- Reading edition
Defines truncated constraint submodules, their normalized dimension differences,
polynomial satisfaction, and vertex coordinates over Witt vectors and rings of integers.
-/

import P.NumberFields.N.NumberFieldWittVanishingReductionsPart2
import P.Arithmetic.C.ConstantTupleReductionStatementsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.PrimeSelectionBound
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField ConstantTuple2
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section Lifts2
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
  (y : V → ι → ResidueClosureWittVectors p)

def constraintSubspace : Constraint ι V → Submodule (PrimeCoordinates.PrimeFieldClosure p) (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .t z T θ => (translatedWeightAbove dep _ (y z) (indicatorWeight2 T) (θ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype
  | .c ω γ => (weightBelow p dep _ (fun l => (ω l : ℝ)) (γ * N)).comap (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N).subtype

def expressionSubspace : LatticeExpression (Constraint ι V) → Submodule (PrimeCoordinates.PrimeFieldClosure p) (truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N)
  | .atom a => constraintSubspace p dep N y a
  | .sup x x' => expressionSubspace x ⊓ expressionSubspace x'
  | .inf x x' => expressionSubspace x ⊔ expressionSubspace x'

def normalizedDimDrop (x x' : LatticeExpression (Constraint ι V)) : ℝ :=
  ((Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubspace p dep N y x') : ℝ) -
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (expressionSubspace p dep N y x ⊓ expressionSubspace p dep N y x' : Submodule _ _)) /
    Module.finrank (PrimeCoordinates.PrimeFieldClosure p) (TruncatedDual p dep (PrimeCoordinates.PrimeFieldClosure p) N)

def satisfiesExpression (w : LatticeExpression (Constraint ι V)) (Q : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) dep) : Prop :=
  ∃ h : Q ∈ truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N, (⟨Q, h⟩ : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N) ∈ expressionSubspace p dep N y w
end Lifts2

def substitutedWittFamily (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) :
    CoordinateFamily p κ (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : ι => n) :=
  fun c => eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)) (ρ c)

section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ} {p : ℕ} [Fact p.Prime]

open Classical in
def inputTupleValue (n : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => z (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : ResidueClosureWittVectors p)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : ResidueClosureWittVectors p)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : ResidueClosureWittVectors p)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : ResidueClosureWittVectors p) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def vertexWittFamily (n : ℕ) (z : ι → ResidueClosureWittVectors p) (ρ : κ → MvPolynomial ι (ResidueClosureWittVectors p)) (pl : ℕ → ι)
    (v : VertexInputIndex ι s (vertexInputBound ι n s k)) : AuxiliaryBounds ι κ Unit s → ResidueClosureWittVectors p :=
  CoordinateFamily.iterateFrobenius2 (fun l => n - coordinateDepth ι κ Unit n s l) (inputTupleValue (s := s) (k := k) n z ρ pl v)
end values

section Heights5
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} [Fintype ι] [Fintype κ] {s k : ℕ}

open Classical in
def integralInputTuple (n : ℕ) (y : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (pl : ℕ → ι) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → 𝓞 F
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => y (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => ((g m : ℕ) : 𝓞 F)
    | .inr (.inl c) => eval (fun m => ((g m : ℕ) : 𝓞 F)) (ρ c)
    | .inr (.inr (.inl (j, _))) => ((g (pl j) : ℕ) : 𝓞 F)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then ((g m : ℕ) : 𝓞 F) else 0
    | .inr (.inr (.inr (.inr _))) => 0

open Classical in
def inputDenominatorExp (n : ℕ) (e : ι → ℕ) (pl : ℕ → ι) : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ Unit s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, _))) => e (pl j)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0
end Heights5

end ArithmeticCore.NumberFields.PrimeSelectionBound
