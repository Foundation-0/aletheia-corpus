/- Reading edition
Defines a size class with a cubic lower bound, stage data tuples, standing scale bounds,
normalized coordinate weights, grid expressions and iterated stage rules that assemble a
finite rule system.
-/

import P.Arithmetic.S.StageProductMembershipCriteriaPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression dimensionGain)

class Size2 where
  sz : ℕ → ℕ
  hundred_le_lam : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  exists_bounded_coeffs_det_ne_zero : ℕ → ℕ → ℕ → ℕ
  le_right : ∀ d n M, exists_bounded_coeffs_det_ne_zero d n M ≤ dimensionDepthBound d n M

variable [Size2]

abbrev RuleParameters (ι φ : Type) (s k : ℕ) : Type :=
  (ι → Fin (Size2.sz k)) × (Fin s → Fin (k * k * Size2.sz k + 1)) × (Fin s → φ → Fin (k + 1)) × (Fin s → φ → Bool)

def amplifiedGridBound (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Size2.exists_bounded_coeffs_det_ne_zero (Fintype.card ι) n (depthScaleCeiling k s)
def extendGridIndex2 {ι : Type} [Fintype ι] {n s k : ℕ} (g : ι → Fin (amplifiedGridBound ι n s k + 1)) (m : ι) : Fin (vertexInputBound ι n s k + 1) :=
  (g m).castLE (Nat.succ_le_succ (Size2.le_right _ _ _))

section ruleSystem
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

structure ScaleBounds3 : Prop where
  le : s ≤ k
  pos : 0 < errorThreshold2 k s
  count : baseSet2 k s s / Size2.sz k < (errorThreshold2 k s / 2) ^ Fintype.card (CoordIndex (coordinateDepth ι κ φ n s))
  theta : 3 ≤ errorThreshold2 k s * Size2.sz k
  exists_bounded_coeffs_det_ne_zero : amplifiedGridBound ι n s k < Size2.sz k
  log : (k + 1 : ℝ) * Real.log ((hRename2 (Fintype.card ι) n k s + 2) * (k + 1)) + 2 ≤ hEvalAux7 k / k * Size2.sz k
  cmFieldPropertiesProof : (k + 2) ^ s * ((1 + (amplifiedGridBound ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Size2.sz k

variable {ι κ φ s k}
def roundedWeight (x : RuleParameters ι φ s k) (l : ι) : ℝ≥0 := ((max 2 (x.1 l : ℕ) : ℕ) : ℝ≥0) / (Size2.sz k : ℝ≥0)
def baseWeight3 (x : RuleParameters ι φ s k) : AuxiliaryBounds ι κ φ s → ℝ≥0
  | .inl l => roundedWeight x l
  | .inr (.inr (.inr (.inl (_, l)))) => roundedWeight x l
  | _ => 1
def roundedThreshold (x : RuleParameters ι φ s k) (i : Fin s) : ℝ := (x.2.1 i : ℕ) / (Size2.sz k : ℝ)

variable (κ)
open Classical in
def stageGridConstraintJoin (i : Fin s) : LatticeExpression (Constraint (AuxiliaryBounds ι κ φ s) (VertexInputIndex ι s (vertexInputBound ι n s k))) :=
  .joinExpressions (.atom (.t (.inr (.inr (i, fun _ => 0))) (stageSlots2 κ i) (2 * errorThreshold2 k s)))
    ((Finset.univ : Finset (ι → Fin (amplifiedGridBound ι n s k + 1))).toList.map fun g =>
      .atom (.t (.inr (.inr (i, extendGridIndex2 g))) (stageSlots2 κ i) (2 * errorThreshold2 k s)))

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
    { ϖ := .inr (.inr (.inl (i, f))), g := nonnegativeOffsetGap k s (i + 1) (x.2.2.1 i f), P := Pre ⊓ stageGridConstraintJoin κ n i ⊓ baseConstraint κ n }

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
  k := Size2.sz k
  n := n
  dep := coordinateDepth ι κ φ n s
  τ := baseWeight3 x
  o := .inl ()
  small := {v | ∀ i, v ≠ .inr (.inl i)}
  rules := (List.finRange s).map fun i => stageRule2 κ n x i (stageExpression2 κ n x i)
end ruleSystem

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
