import Erdos1183.TerminalPruneRows

/-! The square test needs only one local base and two lists of
offsets in the horizontal interval, even on remote columns. -/

namespace Erdos1183.Terminal.Run.Square
open Finset
open scoped Classical
noncomputable section

variable {k M a j : ℕ} {v : RunRow} {S X Y : Finset ℕ}

abbrev Name (k : ℕ) := ℕ × (Fin k → ℕ) × (Fin k → ℕ)

def names (k M : ℕ) : Finset (Name k) :=
  let L := Fintype.piFinset fun _ : Fin k => range (M+1)
  range (M+1) ×ˢ L ×ˢ L

theorem names_card (k M : ℕ) :
    (names k M).card = (M+1)^(2*k+1) := by
  simp only [names,card_product,card_range,Fintype.card_piFinset,prod_const,
    card_univ,Fintype.card_fin]
  rw [pow_succ',two_mul,pow_add]

def start (p : Name k) (i : Fin k × Fin k) := p.1+p.2.1 i.1+p.2.2 i.2

theorem normalize (hk : 0 < k) (hx : X.card = k) (hy : Y.card = k)
    (hs : ∀ x ∈ X, ∀ y ∈ Y, a+x+y ∈ verticalPositions S M v) :
    ∃ p ∈ names k M, ∃ f : Fin k ↪ ℕ, ∃ g : Fin k ↪ ℕ,
      (∀ i, f i ∈ X) ∧ (∀ i, g i ∈ Y) ∧
      ∀ i, v.base+start p i = a+f i.1+g i.2 := by
  have hx' : X.Nonempty := card_pos.mp (hx.symm ▸ hk)
  have hy' : Y.Nonempty := card_pos.mp (hy.symm ▸ hk)
  let x := X.min' hx'
  let y := Y.min' hy'
  have hX : x ∈ X := min'_mem _ _
  have hY : y ∈ Y := min'_mem _ _
  let ex := (Fintype.equivFinOfCardEq (α := ↥X)
    (by simpa using hx : Fintype.card ↥X = k)).symm
  let ey := (Fintype.equivFinOfCardEq (α := ↥Y)
    (by simpa using hy : Fintype.card ↥Y = k)).symm
  let f : Fin k ↪ ℕ := ⟨fun i => (ex i).val,fun _ _ he => ex.injective (Subtype.ext he)⟩
  let g : Fin k ↪ ℕ := ⟨fun i => (ey i).val,fun _ _ he => ey.injective (Subtype.ext he)⟩
  have hf (i : Fin k) : f i ∈ X := (ex i).2
  have hg (i : Fin k) : g i ∈ Y := (ey i).2
  obtain ⟨ha,hb,_⟩ := verticalPositions_mem.mp (hs _ hX _ hY)
  let p : Name k := (a+x+y-v.base,fun i => f i-x,fun i => g i-y)
  refine ⟨p,?_,f,g,hf,hg,?_⟩
  · refine mem_product.mpr ⟨mem_range.mpr (by dsimp [p];omega),mem_product.mpr
      ⟨Fintype.mem_piFinset.mpr ?_,Fintype.mem_piFinset.mpr ?_⟩⟩
    · intro i
      have := (verticalPositions_mem.mp (hs _ (hf i) _ hY)).2.1
      exact mem_range.mpr (by dsimp [p];omega)
    intro i
    have := (verticalPositions_mem.mp (hs _ hX _ (hg i))).2.1
    exact mem_range.mpr (by dsimp [p];omega)
  intro i
  have : x ≤ f i.1 := min'_le _ _ (hf _)
  have : y ≤ g i.2 := min'_le _ _ (hg _)
  dsimp [start,p]
  omega

end
end Erdos1183.Terminal.Run.Square
