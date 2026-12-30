module

public import AbcConjecture.Foundations.Tiling.TileLaws.Comparison
public import AbcConjecture.Foundations.Tiling.GeneralizedTiles.DirectSum
import AbcConjecture.Foundations.Tiling.PowerParts.Entries
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileLaws
open TileContexts
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Bit} {j : ℕ}
  (φ : IntegralFunctional (TileParty E))

abbrev tileWeightedValue (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (I : Finset Bit) (j : ℕ) : ℝ :=
  φ.letterWeightedValue (tile s I E j) (tileWt s I E j)

theorem exists_term {s : Sys Bit ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : ∃ u, (tileNet s I E j).c u ≠ 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hr
  exact ⟨(r, i, (Words.nonempty hj).some), Int.cast_ne_zero.2 hi⟩

theorem tile_ne_zero_of {s : Sys Bit ρ κ} (h : s.v ≠ 0) (hj : #I ≤ j) : tile s I E j ≠ 0 := by
  obtain ⟨⟨r, i, ω⟩, hu⟩ := exists_term (E := E) h hj
  exact Function.ne_iff.2 ⟨tileLetters s I E j r i ω, (PowerParts.tile_letters r i ω).symm ▸ hu⟩

omit [Fintype ρ] [Fintype κ] in
theorem ne_zero_of_valid [DecidableEq ρ] [Nonempty ρ] {s : Sys Bit ρ κ} {Q : LeveledPartitionParty Bit → Prop} (hs : s.Valid Q) :
    s.v ≠ 0 := fun h => by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  simpa [h] using hi r

theorem tileWeightedValue_embed {s : Sys Bit ρ κ} {σ : Sys Bit ρ' κ'} {f : ρ → ρ'} {g : κ → κ'} (hf : Function.Injective f)
    (hg : Function.Injective g) (hv : ∀ r i, σ.v (f r) (g i) = s.v r i)
    (h0 : ∀ r i, σ.v r i ≠ 0 → r ∈ Set.range f ∧ i ∈ Set.range g) (hx : ∀ i, σ.x (g i) = s.x i)
    (hβ : ∀ i, σ.β (g i) = s.β i) (hs : s.v ≠ 0) (hj : #I ≤ j) : tileWeightedValue φ σ I j = tileWeightedValue φ s I j := by
  rw [tileWeightedValue, tileWeightedValue, ← tileNet_val, ← tileNet_val]
  refine (Net.val_eq_of_supp (N := tileNet σ I E j) (N' := tileNet s I E j) φ _ (fun u => (f u.1, g u.2.1, u.2.2))
    ?_ (fun u => congrArg Int.cast (hv _ _)) ?_ (exists_term hs hj) ?_).symm
  · rintro ⟨r, i, ω⟩ hu
    by_contra hne
    obtain ⟨⟨r, rfl⟩, i, rfl⟩ := h0 r i (Int.cast_ne_zero.1 hne)
    exact hu ⟨(r, i, ω), rfl⟩
  · rintro ⟨r, i, ω⟩ ⟨r', i', ω'⟩ ((_ | _) | a) <;> simp [tileNet, tileLetters, hf.eq_iff, hg.eq_iff, hx]
  · rintro ⟨r, i, ω⟩
    simp [tileNet, tileLetters, tileWt, hx, hβ]

def blocks (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') (v : Matrix ρ κ ℤ) (v' : Matrix ρ' κ' ℤ) :
    Sys Bit (ρ ⊕ ρ') (κ ⊕ κ') :=
  ⟨Matrix.fromBlocks v 0 0 v', (s.sum s').x, (s.sum s').β⟩

theorem tileWeightedValue_blocks_left {s : Sys Bit ρ κ} (s' : Sys Bit ρ' κ') (hs : s.v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ (blocks s s' s.v 0) I j = tileWeightedValue φ s I j := by
  refine tileWeightedValue_embed φ Sum.inl_injective Sum.inl_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [blocks]

theorem tileWeightedValue_blocks_right (s : Sys Bit ρ κ) {s' : Sys Bit ρ' κ'} (hs : s'.v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ (blocks s s' 0 s'.v) I j = tileWeightedValue φ s' I j := by
  refine tileWeightedValue_embed φ Sum.inr_injective Sum.inr_injective (fun _ _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl) hs hj
  rintro (r | r) (i | i) <;> simp [blocks]

private theorem tile_sum (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') :
    tile (s.sum s') I E j = tile (blocks s s' s.v 0) I E j + tile (blocks s s' 0 s'.v) I E j := by
  funext z
  simp only [tile, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = tileLetters (s.sum s') I E j r i ω
  · rw [ite_eq_left h, ite_eq_left (by exact h), ite_eq_left (by exact h)]
    rcases r with r | r <;> rcases i with i | i <;> simp [blocks, Sys.sum, Sys.block]
  · rw [ite_eq_right h, ite_eq_right (by exact h), ite_eq_right (by exact h), add_zero]

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
theorem sum_ne_zero {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (h : s.v ≠ 0 ∨ s'.v ≠ 0) : (s.sum s').v ≠ 0 := fun h0 => by
  have h1 := Matrix.fromBlocks_inj.1 (h0.trans Matrix.fromBlocks_zero.symm)
  exact h.elim (· h1.1) (· h1.2.2.2)

theorem exp_tileWeightedValue_sum_le {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.v ≠ 0) (hs' : s'.v ≠ 0) (hj : #I ≤ j)
    (hG : 0 < φ.G) : Real.exp (tileWeightedValue φ (s.sum s') I j / φ.G) ≤
      Real.exp (tileWeightedValue φ s I j / φ.G) + Real.exp (tileWeightedValue φ s' I j / φ.G) := by
  classical
  set T : Bool → _ := fun b => if b then tile (blocks s s' s.v 0) I E j else tile (blocks s s' 0 s'.v) I E j
  have hT : ∑ b, T b = tile (s.sum s') I E j := by simp [T, tile_sum]
  have h := φ.exp_weightedValue_sum_le_sum_exp T (tileWt (s.sum s') I E j) le_rfl hG (hT ▸ tile_ne_zero_of (sum_ne_zero (.inl hs)) hj)
  rw [hT] at h
  refine h.trans ((sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le).trans_eq ?_)
  rw [Fintype.sum_bool, ← tileWeightedValue_blocks_left φ s' hs hj, ← tileWeightedValue_blocks_right φ s hs' hj]
  rfl

theorem val_tile_withUnit {M : Type} [Fintype M] {S : Finset (TileParty E)} (ho : .inl false ∈ S) (m₀ : M)
    {s : Sys Bit ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    (withUnit ho m₀ (tileNet s I E j)).val φ (.inl false) (fun a => tileWt s I E j (.inl false) a.1) =
      tileWeightedValue φ s I j + φ.g S * Real.log (Fintype.card M) :=
  (val_withUnit φ ho m₀ (exists_term hs hj) _).trans (congrArg (· + _) (tileNet_val φ s))

theorem tileWeightedValue_sum_self {s : Sys Bit ρ κ} (hs : s.v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ (s.sum s) I j = tileWeightedValue φ s I j + φ.g univ * Real.log 2 := by
  have h := val_tile_withUnit φ (mem_univ _) false hs hj
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  rw [← h, tileWeightedValue, ← tileNet_val]
  refine (Net.val_eq_of_supp (N := tileNet (s.sum s) I E j) (N' := withUnit (mem_univ _) false (tileNet s I E j)) φ _
    (fun u => if u.2 then (.inl u.1.1, .inl u.1.2.1, u.1.2.2) else (.inr u.1.1, .inr u.1.2.1, u.1.2.2))
    ?_ ?_ ?_ ((exists_term hs hj).elim fun u hu => ⟨(u, false), hu⟩) ?_).symm
  · rintro ⟨r | r, i | i, ω⟩ hu
    · exact absurd ⟨((r, i, ω), true), rfl⟩ hu
    · exact Int.cast_zero
    · exact Int.cast_zero
    · exact absurd ⟨((r, i, ω), false), rfl⟩ hu
  · rintro ⟨u, _ | _⟩ <;> rfl
  · rintro ⟨⟨r, i, ω⟩, _ | _⟩ ⟨⟨r', i', ω'⟩, _ | _⟩ ((_ | _) | a) <;>
      simp [withUnit, tileNet, tileLetters, Sys.sum, Sys.block]
  · rintro ⟨u, _ | _⟩ <;> rfl

private def blockDeg : TileParty E → TLetter (ρ ⊕ ρ') (κ ⊕ κ') I j → ℕ
  | .inl false, (.inl (.inr _), _) => 1
  | .inl true, (.inr (.inl _), _) => 1
  | _, _ => 0

theorem tileWeightedValue_sum_le_block (s : Sys Bit ρ κ) (u : Matrix ρ κ' ℤ) (s' : Sys Bit ρ' κ') (hs : (s.sum s').v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ (s.sum s') I j ≤ tileWeightedValue φ (s.block u s') I j := by
  refine weightedValue_lowestDegree_le φ blockDeg 1 (fun x hx => ?_) (fun x => ?_) (tile_ne_zero_of hs hj) _
  · obtain ⟨r, i, ω, rfl, hv⟩ := PowerParts.exists_of_tile_ne_zero hx
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, blockDeg, tileLetters, Sys.block] at hv ⊢
  by_cases hx : ∃ r i ω, x = tileLetters (s.sum s') I E j r i ω
  · obtain ⟨r, i, ω, rfl⟩ := hx
    rw [PowerParts.tile_letters, show tile (s.block u s') I E j (tileLetters (s.sum s') I E j r i ω) = _ from
      PowerParts.tile_letters r i ω]
    rcases r with r | r <;> rcases i with i | i <;>
      simp [Fintype.sum_sum_type, blockDeg, tileLetters, Sys.sum, Sys.block]
  · have h0 (w : Matrix ρ κ' ℤ) : tile (s.block w s') I E j x = 0 := by_contra fun h =>
      let ⟨r, i, ω, h1, _⟩ := PowerParts.exists_of_tile_ne_zero h
      hx ⟨r, i, ω, h1⟩
    rw [h0 u, ite_self]
    exact h0 0

end AbcFoundations.Tiling.TileLaws
