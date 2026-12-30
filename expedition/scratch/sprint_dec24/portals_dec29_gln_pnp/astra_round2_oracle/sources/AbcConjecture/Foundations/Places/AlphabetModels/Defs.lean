module

public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus
public import AbcConjecture.Foundations.Places.Tensor
public import AbcConjecture.Foundations.Places.JoinDegree

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

structure ModelOn (N : Type) [Alphabet N] [DecidableEq N] where
  M : FiniteLengthSystem.{0} ℚ
  mass : M.mass = 1
  F : LeveledPartitionParty N → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → LeveledPartitionParty N) (a : κ → ℝ)
    (g : Equiv.Perm (Omega N)), (∀ i, (x i).Chain) → IsRenaming g →
    FiniteLengthSystem.lg (colSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteLengthSystem.lg (colSpan v fun i => (F (x i)).step (a i))
  normal : ChainNormal LeveledPartitionParty.Chain F
  add : ∀ (I I' : Finset N) (x x' : LeveledPartitionParty N), x.Chain → x'.Chain → x.IsOn I → x'.IsOn I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : ProductLaw LeveledPartitionParty.Chain F
  Δ : ℕ → SysFun N
  towers : Towers LeveledPartitionParty.Chain (joinDeg F) Δ

def Model.toModelOn (m : Model) : ModelOn Bit :=
  ⟨m.M, m.mass, m.F, m.move, m.normal, m.add, m.prod, m.Δ, m.towers⟩

structure Rep (Q : LeveledPartitionParty N → Prop) (J : SysFun N) (M : FiniteLengthSystem.{0} ℚ) (F : LeveledPartitionParty N → M.F) : Prop where
  mass : M.mass = 1
  zero : F LeveledPartitionParty.zero = 0
  deg : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q → joinDeg F s = J s

def stepsOf {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} (Q : LeveledPartitionParty N → Prop) (F : LeveledPartitionParty N → M.F) : Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ U = (F x).step a}
def leveledPartitionPartyStepAtom {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} (Q : LeveledPartitionParty N → Prop) (F : LeveledPartitionParty N → M.F)
    (p : {x // Q x} × ℝ) : M.Sub Unit := (F p.1.1).step p.2

end AbcFoundations
