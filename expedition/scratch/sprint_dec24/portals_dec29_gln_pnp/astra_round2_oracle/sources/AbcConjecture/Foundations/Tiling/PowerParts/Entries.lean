module

public import AbcConjecture.Foundations.Tiling.PowerParts.Defs
public import AbcConjecture.Foundations.Tiling.PowerParts.TypeClasses

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PowerParts
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {j n : ℕ}
  {s : Sys Bit ρ κ} {τ : TileParty E → κ ⊕ ρ → ℕ}

omit [Fintype ρ] [Fintype κ] in
theorem tileLetters_inj {r r' : ρ} {i i' : κ} {ω ω' : Words I j}
    (h : tileLetters s I E j r i ω = tileLetters s I E j r' i' ω') : r = r' ∧ i = i' ∧ ω = ω' := by
  have ho := congrFun h (.inl false)
  have ht := congrFun h (.inl true)
  simp only [tileLetters, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at ho ht
  exact ⟨ht.1, ho.1, Words.label_bot_injective ho.2⟩

theorem tile_letters (r : ρ) (i : κ) (ω : Words I j) : tile s I E j (tileLetters s I E j r i ω) = s.v r i := by
  rw [tile, sum_eq_single r, sum_eq_single i, sum_eq_single ω, ite_eq_left rfl]
  · exact fun ω' _ h => ite_eq_right fun e => h (tileLetters_inj e).2.2.symm
  · simp
  · exact fun i' _ h => sum_eq_zero fun _ _ => ite_eq_right fun e => h (tileLetters_inj e).2.1.symm
  · simp
  · exact fun r' _ h => sum_eq_zero fun _ _ => sum_eq_zero fun _ _ =>
      ite_eq_right fun e => h (tileLetters_inj e).1.symm
  · simp

theorem exists_of_tile_ne_zero {z : TileParty E → TLetter ρ κ I j} (h : tile s I E j z ≠ 0) :
    ∃ r i ω, z = tileLetters s I E j r i ω ∧ s.v r i ≠ 0 := by
  obtain ⟨r, -, h1⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨i, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨ω, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
  exact ⟨r, i, ω, by simpa using h3⟩

theorem integral_tile : Integral (tile s I E j) := fun z => by
  rcases eq_or_ne (tile s I E j z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, rfl, -⟩ := exists_of_tile_ne_zero h
    exact ⟨s.v r i, tile_letters r i ω⟩

def idx (r : ρ) (i : κ) : TileParty E → κ ⊕ ρ
  | .inl false => .inl i
  | .inl true => .inr r
  | .inr _ => .inl i

omit [Fintype ρ] [Fintype κ] in
theorem tileLetters_fst (r : ρ) (i : κ) (ω : Words I j) (v : TileParty E) :
    (tileLetters s I E j r i ω v).1 = idx r i v := by
  rcases v with (_ | _) | _ <;> rfl

def entry (s : Sys Bit ρ κ) (E : Finset ℝ) (r : Fin n → ρ) (i : Fin n → κ) (ω : Fin n → Words I j) (v : TileParty E)
    (k : Fin n) : TLetter ρ κ I j :=
  tileLetters s I E j (r k) (i k) (ω k) v

structure Occurs (s : Sys Bit ρ κ) (τ : TileParty E → κ ⊕ ρ → ℕ) (r : Fin n → ρ) (i : Fin n → κ) : Prop where
  type : ∀ v, cnt (fun a => a) (fun k => idx (r k) (i k) v) = τ v
  ne : ∀ k, s.v (r k) (i k) ≠ 0

variable {r : Fin n → ρ} {i : Fin n → κ}

omit [Fintype ρ] [Fintype κ] in
theorem cnt_entry (ω : Fin n → Words I j) (v : TileParty E) :
    cnt (fun a => a.1) (entry s E r i ω v) = cnt (fun a => a) fun k => idx (r k) (i k) v :=
  funext fun _ => cnt_congr fun k => by rw [entry, tileLetters_fst]

theorem Occurs.tilePart_entry (h : Occurs s τ r i) (ω : Fin n → Words I j) :
    tilePart s I E j n τ (entry s E r i ω) = ∏ k, (s.v (r k) (i k) : ℚ) := by
  rw [tilePart, part_of_type _ _ fun v => (cnt_entry ω v).trans (h.type v)]
  exact prod_congr rfl fun k _ => tile_letters (r k) (i k) (ω k)

theorem Occurs.tilePart_ne_zero (h : Occurs s τ r i) (ω : Fin n → Words I j) :
    tilePart s I E j n τ (entry s E r i ω) ≠ 0 := by
  rw [h.tilePart_entry]
  exact prod_ne_zero_iff.2 fun k _ => Int.cast_ne_zero.2 (h.ne k)

theorem exists_entry {z : TileParty E → Fin n → TLetter ρ κ I j} (h : tilePart s I E j n τ z ≠ 0) :
    ∃ r i ω, Occurs s τ r i ∧ z = entry s E r i ω := by
  choose r i ω hz hv using fun k =>
    exists_of_tile_ne_zero (prod_ne_zero_iff.1 (power_ne_zero_of_part_ne_zero h) k (mem_univ k))
  obtain rfl : z = entry s E r i ω := funext fun v => funext fun k => congrFun (hz k) v
  exact ⟨r, i, ω, ⟨fun v => (cnt_entry ω v).symm.trans (type_of_part_ne_zero h v), hv⟩, rfl⟩

theorem exists_occurs (h : tilePart s I E j n τ ≠ 0) :
    ∃ (r : Fin n → ρ) (i : Fin n → κ) (_ : Fin n → Words I j), Occurs s τ r i := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h
  obtain ⟨r, i, ω, ho, -⟩ := exists_entry hz
  exact ⟨r, i, ω, ho⟩

theorem integral_tilePart : Integral (tilePart s I E j n τ) := fun z => by
  rcases eq_or_ne (tilePart s I E j n τ z) 0 with h | h
  · exact ⟨0, by simpa using h⟩
  · obtain ⟨r, i, ω, ho, rfl⟩ := exists_entry h
    exact ⟨∏ k, s.v (r k) (i k), by rw [ho.tilePart_entry, Int.cast_prod]⟩

omit [Fintype ρ] [Fintype κ] in
theorem Occurs.col (h : Occurs s τ r i) : cnt (fun a => a) i = colCount τ := by
  funext c
  rw [colCount, ← h.type]
  exact cnt_congr fun _ => Sum.inl_injective.eq_iff.symm

omit [Fintype ρ] [Fintype κ] in
theorem Occurs.row (h : Occurs s τ r i) : cnt (fun a => a) r = rowCount τ := by
  funext c
  rw [rowCount, ← h.type]
  exact cnt_congr fun _ => Sum.inr_injective.eq_iff.symm

end AbcFoundations.Tiling.PowerParts
