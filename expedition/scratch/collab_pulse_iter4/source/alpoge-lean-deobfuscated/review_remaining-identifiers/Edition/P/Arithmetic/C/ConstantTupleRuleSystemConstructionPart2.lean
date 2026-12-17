/- Reading edition
Defines numerical offsets, coordinate weights, stage constraints, and recursive rule
systems, then enumerates the systems and constructs their integer points and Witt
coordinate embeddings.
-/

import P.Arithmetic.I.IntegerVanishingAndConstraintSpacesPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

section size_and_grid_log_bounds
def hEvalAux7 (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)
def quadraticFactor (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k
def growthScale (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * quadraticFactor k) * (hEvalAux7 k / (k : ℝ) ^ 2) ^ (s - j)
def errorThreshold2 (k s : ℕ) : ℝ := growthScale k s 1 * hEvalAux7 k / (20 * (k : ℝ) ^ 2)
def stageError (k s j : ℕ) : ℝ := (1 + 2 * ((s - j : ℕ) : ℝ)) * errorThreshold2 k s
def tailOffsetBound (k s j : ℕ) : ℝ := errorThreshold2 k s + quadraticFactor k * ∑ i ∈ Finset.Ioc j s, growthScale k s i
def hInCone (k s j : ℕ) (N : ℝ) : ℕ := ⌊growthScale k s j * N⌋₊
def hShiftEq3 (k s j G : ℕ) : ℝ := G * (growthScale k s j - 2 * growthScale k s (j - 1) - 4 * errorThreshold2 k s) - 4 * errorThreshold2 k s
def nonnegativeOffsetGap (k s j G : ℕ) : ℝ := max 0 (hShiftEq3 k s j G)
def adjustedWeightThreshold (k s j : ℕ) (γ' : ℝ) : ℝ := growthScale k s j * γ' + stageError k s j + errorThreshold2 k s
def depthScaleCeiling (k s : ℕ) : ℕ := ⌈(k : ℝ) / errorThreshold2 k s⌉₊
def hRename2 (d n k s : ℕ) : ℕ := dimensionDepthBound d n (depthScaleCeiling k s)
def baseSet2 (k s j : ℕ) : ℝ := ((k : ℝ) ^ 2 / (3 * hEvalAux7 k) + 2) ^ (j + 1) / (growthScale k s 1 * hEvalAux7 k)
end size_and_grid_log_bounds

def vertexInputBound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := hRename2 (Fintype.card ι) n k s

abbrev AuxiliaryBounds (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit
noncomputable instance (priority := high) instDecidableEq8 (ι κ φ : Type) (s : ℕ) : DecidableEq (AuxiliaryBounds ι κ φ s) := Classical.decEq _

abbrev VertexInputIndex (ι : Type) (s B : ℕ) : Type := Unit ⊕ Fin s ⊕ (Fin s × (ι → Fin (B + 1)))

abbrev RuleParameters (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (importedConstantSizeC k)) × (Fin s → Fin (k * k * importedConstantSizeC k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

section ruleSystem
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

def coordinateDepth : AuxiliaryBounds ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n

variable {ι κ φ s k}
def roundedWeight (x : RuleParameters ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (importedConstantSizeC k : ℝ≥0)
def baseWeight3 (x : RuleParameters ι φ s k) : AuxiliaryBounds ι κ φ s → ℝ≥0
  | .inl l => roundedWeight x l
  | .inr (.inr (.inr (.inl (_, l)))) => roundedWeight x l
  | _ => 1
def roundedThreshold (x : RuleParameters ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (importedConstantSizeC k : ℝ)

variable (κ)
open Classical in
def stageSlots2 (i : Fin s) : Finset (AuxiliaryBounds ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inr (.inr (.inl (j, _)))) => j ≤ i
    | _ => True
open Classical in
def baseConstraintSlots : Finset (AuxiliaryBounds ι κ φ s) :=
  Finset.univ.filter fun l => match l with
    | .inr (.inl _) => True
    | .inr (.inr (.inr (.inr _))) => True
    | _ => False
variable {κ}

variable (κ)
def stageConstraint (i : Fin s) : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) := .atom (.t (.inr (.inl i)) (stageSlots2 κ i) (errorThreshold2 k s))
open Classical in
def stageTupleConstraintJoin (i : Fin s) : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) :=
  .joinExpressions (.atom (.t (.inr (.inr (i, fun _ => 0))) (stageSlots2 κ i) (2 * errorThreshold2 k s)))
    ((Finset.univ : Finset (ι → Fin (vertexInputBound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, g))) (stageSlots2 κ i) (2 * errorThreshold2 k s)))
def baseConstraint : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) := .atom (.t (.inl ()) (baseConstraintSlots κ) (errorThreshold2 k s))

open Classical in
def stageWeight3 (x : RuleParameters ι φ s k) (i : Fin s) : AuxiliaryBounds ι κ φ s → ℝ≥0 := fun l => if l ∈ stageSlots2 κ i then baseWeight3 x l else 0

open Classical in
def stageRule2 (x : RuleParameters ι φ s k) (i : Fin s) (Pre : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))) :
    Rule2 (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)) where
  z := .inr (.inl i)
  T := stageSlots2 κ i
  θ := errorThreshold2 k s
  ω := stageWeight3 κ x i
  γ := adjustedWeightThreshold k s (i + 1) (roundedThreshold x i)
  pl := ((Finset.univ : Finset φ).toList.filter fun f => x.2.2.2 i f).map fun f =>
    { ϖ := .inr (.inr (.inl (i, f))), g := nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ stageTupleConstraintJoin κ n i ⊓ baseConstraint κ n }

def stageExpression2 (x : RuleParameters ι φ s k) : ℕ → LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k)))
  | 0 => baseConstraint κ n
  | j + 1 => if h : j < s then stageExpression2 x j ⊓ (stageRule2 κ n x ⟨j, h⟩ (stageExpression2 x j)).K (.inl ()) else stageExpression2 x j

def leftConstraintExpr (x : RuleParameters ι φ s k) (i : Fin s) : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) :=
  (stageRule2 κ n x i (stageExpression2 κ n x i)).K (.inl ())

variable (ι φ s k)
open Classical in
def ruleSystem (x : RuleParameters ι φ s k) : RuleSystem where
  ι := AuxiliaryBounds ι κ φ s
  V := VertexInputIndex ι s (vertexInputBound ι n s k)
  fin := inferInstance
  dec := instDecidableEq8 ι κ φ s
  k := importedConstantSizeC k
  n := n
  dep := coordinateDepth ι κ φ n s
  τ := baseWeight3 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => stageRule2 κ n x i (stageExpression2 κ n x i)

open Classical in
def tupleRuleSystems : List RuleSystem := (Finset.univ : Finset (RuleParameters ι φ s k)).toList.map (ruleSystem ι κ φ n s k)
end ruleSystem

section NullstellensatzBounds
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
open Classical in
def vertexInput (n : ℕ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) :
    VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => z m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => eval z (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then z m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l => match l with
    | .inl m => (g m : ℤ)
    | .inr (.inl c) => eval (fun m => (g m : ℤ)) (ρ c)
    | .inr (.inr (.inl (j, f))) => eval (fun m => (g m : ℤ)) (u j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then (g m : ℤ) else 0
    | .inr (.inr (.inr (.inr _))) => 0

def includeWittCoord (n : ℕ) (v : CoordIndex (fun _ : ι => n)) : CoordIndex (coordinateDepth ι κ φ n s) := ⟨(.inl v.1.1, v.1.2), v.2⟩
def copyIndex (p : ℕ) [Fact p.Prime] (n : ℕ) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n) →ₐ[PrimeCoordinates.PrimeFieldClosure p] CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (coordinateDepth ι κ φ n s) :=
  rename (includeWittCoord (κ := κ) (φ := φ) (s := s) n)
end NullstellensatzBounds

end ArithmeticCore.ConstantTuple2
