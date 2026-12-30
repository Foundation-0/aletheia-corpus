module

public import AbcConjecture.Foundations.HadamardValuedLattices
public import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

open Classical in
def PP.Sub.tens {R : Type} [CommRing R] {M : PP.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ) : M.Sub (ι × κ) :=
  (PP.Sub.pi fun _ : κ => S) ⊓
    (PP.Sub.pi fun _ : ι => T).comap fun (p : κ × ι) (q : ι × κ) => if p = q.swap then 1 else 0

variable {N : Type} [Alphabet N] [DecidableEq N] {K : Type} [Field K]

def colSpan {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) :
    M.Sub ρ :=
  ⨆ i, PP.Sub.col (fun j => (v j i : K)) (U i)

open Classical in
def joinDeg {M : FiniteLengthSystem.{u} K} (F : LeveledPartitionParty N → M.F) : SysFun N := fun {ρ _} s =>
  if h : Finite ρ then
    haveI := @Fintype.ofFinite ρ h
    ∫ b, (FiniteLengthSystem.lg (colSpan s.v fun i => (F (s.x i)).step (b - s.β i)) -
      if b < 0 then (Fintype.card ρ : ℝ) else 0)
  else 0

def stepsOn {M : FiniteLengthSystem.{u} K} (Q : LeveledPartitionParty N → Prop) (F : LeveledPartitionParty N → M.F) (I : Finset N) :
    Set (M.Sub Unit) :=
  {U | ∃ x a, Q x ∧ x.IsOn I ∧ U = (F x).step a}

def ProductLaw {M : FiniteLengthSystem.{u} K} (Q : LeveledPartitionParty N → Prop) (F : LeveledPartitionParty N → M.F) : Prop :=
  ∀ (I I' : Finset N), Disjoint I I' → ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : M.Sub ι) (T : M.Sub κ), PP.Word (stepsOn Q F I) ι S → PP.Word (stepsOn Q F I') κ T →
    FiniteLengthSystem.lg (M := M) (S.tens T) = FiniteLengthSystem.lg S * FiniteLengthSystem.lg T

def ChainNormal {M : FiniteLengthSystem.{u} K} (Q : LeveledPartitionParty N → Prop) (F : LeveledPartitionParty N → M.F) : Prop :=
  ∀ (I : Finset N) (x x' : LeveledPartitionParty N), Q x → Q x' → LeveledPartitionParty.OneChain I x x' → ∀ p q r : ℝ,
    p ^ 2 = LeveledPartitionParty.entropyInner I x x → p * q = LeveledPartitionParty.entropyInner I x x' →
    q ^ 2 + r ^ 2 = LeveledPartitionParty.entropyInner I x' x' →
    ∀ a b, FiniteLengthSystem.lg (M := M) ((F x).step a ⊓ (F x').step b) = normalCorner p q r a b

open HCone in
structure Model where
  M : FiniteLengthSystem.{0} ℚ
  mass : M.mass = 1
  F : LeveledPartitionParty Bit → M.F
  move : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (x : κ → LeveledPartitionParty Bit) (a : κ → ℝ)
    (g : Equiv.Perm (Omega Bit)), (∀ i, (x i).Chain) → IsRenaming g →
    FiniteLengthSystem.lg (colSpan v fun i => (F ((x i).move g)).step (a i)) =
      FiniteLengthSystem.lg (colSpan v fun i => (F (x i)).step (a i))
  normal : ChainNormal LeveledPartitionParty.Chain F
  add : ∀ (I I' : Finset Bit) (x x' : LeveledPartitionParty Bit), x.Chain → x'.Chain → x.IsOn I → x'.IsOn I' →
    Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  prod : ProductLaw LeveledPartitionParty.Chain F
  Δ : ℕ → SysFun Bit
  towers : Towers LeveledPartitionParty.Chain (joinDeg F) Δ

def ModelExists : Prop := Nonempty Model

end AbcFoundations
