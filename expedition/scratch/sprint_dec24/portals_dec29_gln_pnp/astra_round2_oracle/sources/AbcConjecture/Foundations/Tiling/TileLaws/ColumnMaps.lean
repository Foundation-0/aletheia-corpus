module

public import AbcConjecture.Foundations.Tiling.TileLaws.TileValues
public import AbcConjecture.Foundations.Tiling.TileParts
import AbcConjecture.Foundations.Tiling.PowerParts.Entries
import AbcConjecture.Foundations.Tiling.WeightedValues.DegenerationBoundKey

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.TileLaws
open TileContexts
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] {E : Finset ℝ} {I : Finset Bit} {j : ℕ}
  (φ : IntegralFunctional (TileParty E))

open Classical in
private def monomialColumnTable (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ) :
    TileParty E → TLetter ρ' κ' I j → TLetter ρ κ I j × κ' → ℤ
  | .inl false, a, ((.inl i, l), m) => if a = (.inl m, l) then q i m else 0
  | .inl true, (.inr r', l'), ((.inr r, l), _) => if l' = l then p r' r else 0
  | .inr _, a, ((_, l), m) => if a = (.inl m, l) then 1 else 0
  | _, _, _ => 0

omit [Fintype ρ] [Fintype κ] [Fintype κ'] in
open Classical in
private theorem prod_monomialColumnTable {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i') (m₀ : κ') (r : ρ) (i : κ) (ω : Words I j) (m : κ')
    (x : TileParty E → TLetter ρ' κ' I j) :
    ∏ v, monomialColumnTable p q v (x v) (tileLetters s I E j r i ω v, if v ∈ base E then m else m₀) =
      ∑ r', if x = tileLetters s' I E j r' m ω then p r' r * q i m else 0 := by
  have ho : monomialColumnTable p q (E := E) (.inl false) (x (.inl false)) ((.inl i, ω.lab ⊥), m) =
      if x (.inl false) = (.inl m, ω.lab ⊥) then q i m else 0 := rfl
  rcases eq_or_ne (q i m) 0 with h0 | h0
  · rw [prod_eq_zero (mem_univ (.inl false)) (by simp [tileLetters, base, ho, h0])]
    simp [h0]
  by_cases hx : ∃ r', x = tileLetters s' I E j r' m ω
  · obtain ⟨r', rfl⟩ := hx
    refine Eq.trans ?_ (sum_eq_single r' (fun _ _ h => ite_eq_right fun e => h (PowerParts.tileLetters_inj e).1.symm)
      (by simp)).symm
    simp [Fintype.prod_sum_type, tileLetters, base, monomialColumnTable, hq i m h0]
  · refine Eq.trans ?_ (sum_eq_zero fun r' _ => ite_eq_right fun e => hx ⟨r', e⟩).symm
    by_contra hne
    have h := fun v => prod_ne_zero_iff.1 hne v (mem_univ v)
    obtain ⟨r', hr'⟩ : ∃ r', x (.inl true) = (.inr r', ω.lab ⊥) := by
      have ht := h (.inl true)
      rcases hx' : x (.inl true) with ⟨a | r', l⟩ <;> simp [hx', tileLetters, monomialColumnTable] at ht
      exact ⟨r', by rw [ht.1]⟩
    refine hx ⟨r', funext ?_⟩
    rintro ((_ | _) | a)
    · exact (by simpa [tileLetters, base, ho] using h (.inl false) : _ ∧ _).1
    · exact hr'
    · simpa [tileLetters, base, monomialColumnTable, hq i m h0] using h (.inr a)

theorem tileWeightedValue_le_add_log_card {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (p : Matrix ρ' ρ ℤ) (q : Matrix κ κ' ℤ)
    (hv : s'.v = p * s.v * q) (hq : ∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) (hs : s.v ≠ 0)
    (hs' : s'.v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ s' I j ≤ tileWeightedValue φ s I j + φ.g (base E) * Real.log (Fintype.card κ') := by
  classical
  obtain ⟨⟨-, m₀, -⟩, -⟩ := exists_term (E := E) hs' hj
  rw [← val_tile_withUnit φ o_mem_base m₀ hs hj, tileWeightedValue, ← tileNet_val]
  refine val_le_of_tables (N := withUnit o_mem_base m₀ (tileNet s I E j)) (N' := tileNet s' I E j) φ _ (monomialColumnTable p q)
    (fun u' u => if u'.2 = (u.2, u.1.2.2) then p u'.1 u.1.1 * q u.1.2.1 u.2 else 0)
    ?_ ?_ (exists_term hs' hj) ?_
  · rintro ⟨⟨r, i, ω⟩, m⟩ x
    refine (prod_monomialColumnTable p q (fun i i' h => (hq i i' h).1) m₀ r i ω m x).trans ?_
    refine Eq.trans (sum_congr rfl fun r' _ => ?_) (Fintype.sum_prod_type _).symm
    rw [sum_eq_single (m, ω) (fun _ _ h => by simp [h]) (by simp)]
    simp [tileNet]
  · rintro ⟨r', m, ω⟩
    have h : s'.v r' m = ∑ r, ∑ i, p r' r * q i m * s.v r i := by
      simp only [hv, Matrix.mul_apply, sum_mul, mul_right_comm _ (s.v _ _)]
      exact sum_comm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    refine Eq.trans ?_ (Fintype.sum_prod_type _).symm
    simp [tileNet, withUnit, Fintype.sum_prod_type, h, ite_and]
  · rintro ⟨r', m', ω'⟩ ⟨⟨r, i, ω⟩, m⟩ h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
    obtain ⟨h3, h4⟩ := hq _ _ (right_ne_zero_of_mul h2)
    exact sub_le_sub h4 (congrArg (latWt · I j) h3).le

private theorem card_image_eq {A B : Type} [Fintype A] [DecidableEq B] (e : A ≃ A) {f g : A → B}
    (h : ∀ a b, f (e a) = f (e b) ↔ g a = g b) : #(univ.image f) = #(univ.image g) := by
  refine card_bij (fun b hb => g (e.symm (mem_image.1 hb).choose)) (fun _ _ => mem_image_of_mem _ (mem_univ _))
    (fun b hb b' hb' hg => ?_) fun c hc => ?_
  · rw [← (mem_image.1 hb).choose_spec.2, ← (mem_image.1 hb').choose_spec.2]
    simpa using (h _ _).2 hg
  · obtain ⟨a, -, rfl⟩ := mem_image.1 hc
    have hm : f (e a) ∈ univ.image f := mem_image_of_mem _ (mem_univ _)
    exact ⟨_, hm, (h _ _).1 (by rw [e.apply_symm_apply, (mem_image.1 hm).choose_spec.2])⟩

theorem latWt_move {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) (x : LeveledPartitionParty Bit) :
    latWt (x.move g) I j = latWt x I j := by
  obtain ⟨e, he⟩ := exists_rename hg j
  simp only [latWt, logLabelCount, LeveledPartitionParty.move, card_image_eq e (he _)]

theorem tileWeightedValue_move (s : Sys Bit ρ κ) (s' : Sys Bit ρ' κ') {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I)
    (hs : s.v ≠ 0 ∨ s'.v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ ((s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).sum s') I j = tileWeightedValue φ (s.sum s') I j := by
  have := Words.nonempty hj
  obtain ⟨e, he⟩ := exists_rename hg j
  have hne : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (tileNet s' I E j).c u ≠ 0 :=
    hs.imp (fun h => (Function.ne_iff.1 h).imp fun _ => Function.ne_iff.1) fun h => exists_term h hj
  rw [tileWeightedValue, tileWeightedValue, weightedValue_tile_directSum φ s s' hj hne, weightedValue_tile_directSum φ (s.mapLeveledPartitionParty _) s' hj hne]
  simp only [Sys.mapLeveledPartitionParty, latWt_move hg]
  refine (Ctx.Ψ_congr _ e ?_ _).symm
  rintro (_ | q) a b
  · exact e.injective.eq_iff
  · exact he ..

section mulCol
variable [DecidableEq κ] (s : Sys Bit ρ κ) (i : κ) (a : ℤ) (c : ℝ)

open Classical in
private theorem tile_mulCol (z : TileParty E → TLetter ρ κ I j) :
    tile (s.mulCol i a c) I E j z = (if (z (.inl false)).1 = .inl i then (a : ℚ) else 1) * tile s I E j z := by
  simp only [tile, mul_sum]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i' _ => sum_congr rfl fun ω _ => ?_
  by_cases h : z = tileLetters s I E j r i' ω
  · rw [ite_eq_left (by exact h), ite_eq_left h, h]
    by_cases hi : i' = i <;> simp [Sys.mulCol, tileLetters, hi]
  · rw [ite_eq_right (by exact h), ite_eq_right h, mul_zero]

private theorem tilePart_mulCol (n : ℕ) (τ : TileParty E → κ ⊕ ρ → ℕ) :
    tilePart (s.mulCol i a c) I E j n τ = (a : ℚ) ^ colCount τ i • tilePart s I E j n τ := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hz : ∀ v, cnt (fun a : TLetter ρ κ I j => a.1) (z v) = τ v
  · rw [tilePart, tilePart, part_of_type _ _ hz, part_of_type _ _ hz, colCount, ← hz]
    simp only [pw, tile_mulCol, prod_mul_distrib, prod_ite, prod_const, one_pow, mul_one, cnt]
    congr
  · rw [tilePart, tilePart, part_of_not_type _ _ hz, part_of_not_type _ _ hz, mul_zero]

private theorem typeWt_mulCol (τ : TileParty E → κ ⊕ ρ → ℕ) :
    typeWt (Λ := fun _ => κ ⊕ ρ) (idxWt (s.mulCol i a c) I E j) τ =
      typeWt (Λ := fun _ => κ ⊕ ρ) (idxWt s I E j) τ + c * colCount τ i := by
  have h (i' : κ) : (s.mulCol i a c).β i' = s.β i' + if i' = i then c else 0 := by
    by_cases hi : i' = i <;> simp [Sys.mulCol, hi]
  have hx : (s.mulCol i a c).x = s.x := rfl
  simp [typeWt, Fintype.sum_sum_type, idxWt, h, hx, add_sub_right_comm, add_mul, sum_add_distrib]

theorem tileWeightedValue_mulCol (ha : a ≠ 0)
    (h : ∀ {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      φ.val ((a : ℚ) • T) = φ.val T - 1) (hs : s.v ≠ 0) (hs' : (s.mulCol i a 1).v ≠ 0) (hj : #I ≤ j) :
    tileWeightedValue φ (s.mulCol i a 1) I j = tileWeightedValue φ s I j := by
  have ha' : (a : ℚ) ≠ 0 := Int.cast_ne_zero.2 ha
  have hne (n τ) : tilePart (s.mulCol i a 1) I E j n τ ≠ 0 ↔ tilePart s I E j n τ ≠ 0 := by
    rw [tilePart_mulCol, smul_ne_zero_iff, and_iff_right (pow_ne_zero _ ha')]
  have hval (n τ) (hτ : tilePart s I E j n τ ≠ 0) :
      φ.val (tilePart (s.mulCol i a 1) I E j n τ) + typeWt (Λ := fun _ => κ ⊕ ρ) (idxWt (s.mulCol i a 1) I E j) τ =
        φ.val (tilePart s I E j n τ) + typeWt (Λ := fun _ => κ ⊕ ρ) (idxWt s I E j) τ := by
    rw [tilePart_mulCol, typeWt_mulCol, val_pow_smul φ ha' h hτ]
    ring
  rw [tileWeightedValue, tileWeightedValue, tileWt_eq, tileWt_eq]
  exact le_antisymm
    (weightedValue_le_of_parts φ _ _ _ _ (tile_ne_zero_of hs' hj) fun n τ hτ =>
      ⟨(hne n τ).1 hτ, (hval n τ ((hne n τ).1 hτ)).le⟩)
    (weightedValue_le_of_parts φ _ _ _ _ (tile_ne_zero_of hs hj) fun n τ hτ => ⟨(hne n τ).2 hτ, (hval n τ hτ).ge⟩)

end mulCol
end AbcFoundations.Tiling.TileLaws
