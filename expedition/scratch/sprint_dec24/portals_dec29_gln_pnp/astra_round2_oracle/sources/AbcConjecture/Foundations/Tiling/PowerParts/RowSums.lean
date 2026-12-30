module

public import AbcConjecture.Foundations.Tiling.PowerParts.ChainTile

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.Tiling.PowerParts
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset Bit} {E : Finset ℝ} {j n : ℕ}
  {s : Sys Bit ρ κ} {τ : TileParty E → κ ⊕ ρ → ℕ}

abbrev absEntry (s : Sys Bit ρ κ) (r : ρ) (i : κ) : ℝ := |(s.v r i : ℝ)|

theorem row_sum_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (r : Fin n → ρ) (U : Finset (Fin n → κ)), (∀ i ∈ U, Occurs s τ r i) → ∑ i ∈ U, ∏ k, absEntry s (r k) (i k) ≤ M)
    (a : Fin n → TLetter ρ κ I j) (W : Finset (TileParty E → Fin n → TLetter ρ κ I j)) (hW : ∀ x ∈ W, x (.inl true) = a) :
    ∑ x ∈ W, |(tilePart s I E j n τ x : ℝ)| ≤ M := by
  classical
  by_cases h : ∀ x ∈ W, tilePart s I E j n τ x = 0
  · rwa [sum_eq_zero fun x hx => by rw [h x hx, Rat.cast_zero, abs_zero]]
  push Not at h
  obtain ⟨x₀, hx₀, hne⟩ := h
  obtain ⟨r, i₀, ω, -, rfl⟩ := exists_entry hne
  let U : Finset (Fin n → κ) := {i | Occurs s τ r i}
  have hU (i) (hi : i ∈ U) : Occurs s τ r i := (mem_filter.1 hi).2
  calc ∑ x ∈ W, |(tilePart s I E j n τ x : ℝ)|
      ≤ ∑ x ∈ U.image fun i => entry s E r i ω, |(tilePart s I E j n τ x : ℝ)| := by
        rw [← sum_filter_ne_zero W]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx' => ?_) fun _ _ _ => abs_nonneg _
        obtain ⟨hx, hx0⟩ := mem_filter.1 hx'
        obtain ⟨r', i, ω', ho, rfl⟩ := exists_entry (Rat.cast_ne_zero.1 (abs_ne_zero.1 hx0))
        obtain ⟨rfl, rfl⟩ := entry_t_inj ((hW _ hx).trans (hW _ hx₀).symm)
        exact mem_image_of_mem _ (by simpa [U] using ho)
    _ = ∑ i ∈ U, ∏ k, absEntry s (r k) (i k) := by
        rw [sum_image fun i _ i' _ e => (entry_o_inj (congrFun e _)).1]
        refine sum_congr rfl fun i hi => ?_
        rw [(hU i hi).tilePart_entry, Rat.cast_prod, abs_prod]
        simp only [Rat.cast_intCast]
    _ ≤ M := hM r U hU

theorem exists_joint_bound (hn : 0 < n) (h : tilePart s I E j n τ ≠ 0) :
    ∃ (r₀ : Fin n → ρ) (i₀ : Fin n → κ), Occurs s τ r₀ i₀ ∧ ∀ (a : Fin n → TLetter ρ κ I j)
      (W : Finset (TileParty E → Fin n → TLetter ρ κ I j)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(tilePart s I E j n τ x : ℝ)| ≤
        Real.exp (rowCost (absEntry s) n (joint r₀ i₀) + Fintype.card ρ * Fintype.card κ * Real.log (n + 1)) := by
  classical
  obtain ⟨r₁, i₁, -, h₁⟩ := exists_occurs h
  obtain ⟨⟨r₀, i₀⟩, h₀, hmax⟩ := exists_max_image
    (univ.filter fun p : (Fin n → ρ) × (Fin n → κ) => Occurs s τ p.1 p.2)
    (fun p => rowCost (absEntry s) n (joint p.1 p.2)) ⟨(r₁, i₁), by simpa using h₁⟩
  refine ⟨r₀, i₀, (mem_filter.1 h₀).2, row_sum_le (Real.exp_pos _).le fun r U hU => ?_⟩
  rw [Real.exp_add, mul_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  refine sum_le_of_joint r U _ (Real.exp_pos _).le fun i hi => ?_
  refine (sum_prod_le_exp (absEntry s) hn r (joint r i) _ (fun i' hi' => (mem_filter.1 hi').2) fun i' hi' k => ?_).trans
    (Real.exp_le_exp.2 (hmax (r, i) (by simpa using hU i hi)))
  exact abs_pos.2 (Int.cast_ne_zero.2 ((hU i' (mem_filter.1 hi').1).ne k))

end AbcFoundations.Tiling.PowerParts
