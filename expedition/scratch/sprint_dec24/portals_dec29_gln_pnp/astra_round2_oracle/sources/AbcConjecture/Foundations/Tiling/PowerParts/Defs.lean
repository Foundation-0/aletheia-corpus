module

public import AbcConjecture.Foundations.Tiling.OneSidedTile

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset Bit} {E : Finset ℝ}

abbrev tilePart (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j n : ℕ) (τ : TileParty E → κ ⊕ ρ → ℕ) :
    (TileParty E → Fin n → TLetter ρ κ I j) → ℚ :=
  part (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (tile s I E j) n τ

def idxWt (s : Sys Bit ρ κ) (I : Finset Bit) (E : Finset ℝ) (j : ℕ) : TileParty E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - latWt (s.x i) I j
  | _, _ => 0

abbrev colCount (τ : TileParty E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev rowCount (τ : TileParty E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end AbcFoundations.Tiling
