module

public import AbcConjecture.Foundations.Tiling.WeightedPlaced
public import AbcConjecture.Foundations.Tiling.UniformTypes
public import AbcConjecture.Foundations.Models.FiltrationModel

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open HCone

abbrev TileParty (E : Finset ℝ) : Type := Bool ⊕ E

abbrev TLetter (ρ κ : Type) (I : Finset Bit) (j : ℕ) : Type := (κ ⊕ ρ) × Labels I j

variable {ρ κ : Type}

def tileLetters (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) (r : ρ) (i : κ) (ω : Words I j) :
    TileParty E → TLetter ρ κ I j
  | .inl false => (.inl i, ω.lab ⊥)
  | .inl true => (.inr r, ω.lab ⊥)
  | .inr e => (.inl i, ω.lab (s.x i e))

def tile [Fintype ρ] [Fintype κ] (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ)
    (z : TileParty E → TLetter ρ κ I j) : ℚ :=
  open Classical in
  ∑ r, ∑ i, ∑ ω : Words I j, if z = tileLetters s I E j r i ω then (s.v r i : ℚ) else 0

def tilePlace (E : Finset ℝ) (j : ℕ) (L : ℝ) : TileParty E → E2
  | .inl false => 0
  | .inl true => !₂[0, L]
  | .inr e => !₂[e * wd j, 0]

def tileWt (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) : TileParty E → TLetter ρ κ I j → ℝ
  | .inl false, (.inl i, _) => s.β i - latWt (s.x i) I j
  | _, _ => 0

def tileVal [Fintype ρ] [Fintype κ] {E : Finset ℝ} (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (I : Finset Bit)
    (j : ℕ) (L : ℝ) : ℝ :=
  Fintype.card ρ * (φ.letterWeightedValue (tile s I E j) (tileWt s I E j) - L * (Real.log (Fintype.card ρ) + Lam I j))

def stages : Filter (ℕ × ℕ) := atTop.curry (hyperfilter ℕ : Filter ℕ)

def Local (I : Finset Bit) (E : Finset ℝ) (x : LeveledPartitionParty Bit) : Prop := x.Chain ∧ x.IsOn I ∧ BreaksIn x E

structure ZeroModel (Fl : Flat) where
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
  link : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ),
    s.Valid (Local I E) →
    Tendsto (fun p : ℕ × ℕ => tileVal (toIntegralFunctional Fl.toPFun (tilePlace E p.2 p.1)) s I p.2 p.1) stages
      (𝓝 (joinDeg F s))

end AbcFoundations.Tiling
