module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
public import AbcConjecture.Foundations.Tiling.EvenCover
import AbcConjecture.Foundations.Tiling.GeneralizedTiles.DirectSum

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
variable {F : Flat} {I : Finset Bit} {E : Finset ℝ}

section context
open TileContexts
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']

omit [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] in
private theorem valid_sum {Q : LeveledPartitionParty Bit → Prop} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid Q)
    (hs' : s'.Valid Q) : (s.sum s').Valid Q := by
  refine ⟨Sum.rec hs.1 hs'.1, Sum.rec (fun r => ?_) fun r => ?_⟩
  · obtain ⟨i, hi⟩ := hs.2 r
    exact ⟨.inl i, by rintro (r' | r') <;> simp [Sys.sum, Sys.block, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 r
    exact ⟨.inr i, by rintro (r' | r') <;> simp [Sys.sum, Sys.block, hi]⟩

private theorem local_zero (hE : ∀ a ∈ E, 0 < a) : Local I E LeveledPartitionParty.zero :=
  ⟨⟨⟨∅, Supp.isOn_zero⟩, fun t ht => by rw [Supp.zero_apply, ite_eq_left ht]⟩,
    Supp.isOn_mono Supp.isOn_zero (empty_subset _), hE, fun s t hs hst _ => by
      rw [Supp.zero_apply, Supp.zero_apply, ite_eq_right hs.not_ge, ite_eq_right (hs.trans_le hst).not_ge]⟩

private theorem leveledPartitionParty_add_zero (x : LeveledPartitionParty Bit) : x.add LeveledPartitionParty.zero = x := funext fun t => by
  rw [LeveledPartitionParty.add, Supp.zero_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]

private theorem TileFun.prices (Φ : TileFun F I E) (p : ℕ × ℕ) : HasPlanarUnitExponentsPrice (Φ.Φ p) p.2 p.1 := fun S hS =>
  have : Nonempty S := ⟨⟨_, hS⟩⟩
  (Φ.g_eq p S).trans (F.g_eq_V1 _)

private theorem TileFun.tendsto_context {I₁ I₂ : Finset Bit} (hd : Disjoint I₁ I₂) (Φ : TileFun F (I₁ ∪ I₂) E)
    {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid (Local (I₁ ∪ I₂) E)) (hs' : s'.Valid (Local (I₁ ∪ I₂) E))
    (h : s.IsSystemOn I₁) {x' x'' : LeveledPartitionParty Bit} (hx' : Local (I₁ ∪ I₂) E x') (h' : x'.IsOn I₂)
    (hx'' : Local (I₁ ∪ I₂) E x'') (h'' : x''.IsOn I₂) :
    Tendsto (fun p : ℕ × ℕ => tileVal (Φ.Φ p) ((s.mapLeveledPartitionParty fun x => x.add x').sum s') (I₁ ∪ I₂) p.2 p.1 -
      tileVal (Φ.Φ p) ((s.mapLeveledPartitionParty fun x => x.add x'').sum s') (I₁ ∪ I₂) p.2 p.1) stages (𝓝 0) := by
  rcases isEmpty_or_nonempty (ρ ⊕ ρ') with hρ | hρ
  · simp only [tileVal, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, sub_zero, tendsto_const_nhds]
  obtain ⟨K₁, K₁', h₁⟩ := stage_context (ρ := ρ) hd hs.1 hx' h h'
  obtain ⟨K₂, K₂', h₂⟩ := stage_context (ρ := ρ) hd hs.1 hx'' h h''
  have herr := ((tendsto_err K₁ K₁').add (tendsto_err K₂ K₂')).const_mul (Fintype.card (ρ ⊕ ρ') : ℝ)
  rw [add_zero, mul_zero] at herr
  refine squeeze_zero_norm' ((eventually_stages (#(I₁ ∪ I₂) + 1)).mono fun p ⟨hL, hj⟩ => ?_) herr
  have hj' : #(I₁ ∪ I₂) ≤ p.2 := by omega
  have hne : (∃ r i, s.v r i ≠ 0) ∨ ∃ u, (tileNet s' (I₁ ∪ I₂) E p.2).c u ≠ 0 := by
    obtain ⟨r | r⟩ := hρ
    · obtain ⟨i, hi⟩ := hs.2 r
      exact .inl ⟨r, i, by simp [hi]⟩
    · obtain ⟨i, hi⟩ := hs'.2 r
      exact .inr ⟨(r, i, (Words.nonempty hj').some), by simp [tileNet, hi]⟩
  have e₁ := h₁ p.2 p.1 (directSumContext (Φ.Φ p) s.v s' _ p.2 hne) s.β hj (by exact_mod_cast hL) (Φ.prices p)
  have e₂ := h₂ p.2 p.1 (directSumContext (Φ.Φ p) s.v s' _ p.2 hne) s.β hj (by exact_mod_cast hL) (Φ.prices p)
  rw [tileVal, tileVal, ← mul_sub, sub_sub_sub_cancel_right, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
    weightedValue_tile_directSum _ (s.mapLeveledPartitionParty _) s' hj' hne, weightedValue_tile_directSum _ (s.mapLeveledPartitionParty _) s' hj' hne]
  exact mul_le_mul_of_nonneg_left ((abs_sub_le ..).trans (add_le_add e₁ ((abs_sub_comm ..).trans_le e₂)))
    (Nat.cast_nonneg _)

end context

theorem TileFun.q_context (Φ : TileFun F I E) : LawContext I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' I₁ I₂ x' hs hs' h hx' h' hd h₁ h₂
  obtain ⟨I', hI', hd', rfl⟩ : ∃ I', I₁ ⊆ I' ∧ Disjoint I' I₂ ∧ I' ∪ I₂ = I :=
    ⟨I \ I₂, subset_sdiff.2 ⟨h₁, hd⟩, sdiff_disjoint, sdiff_union_of_subset h₂⟩
  have h0 := Φ.tendsto_context hd' hs hs' (fun i => Supp.isOn_mono (h i) hI') hx' h' (local_zero hx'.2.2.1)
    (Supp.isOn_mono Supp.isOn_zero (empty_subset _))
  have hzero : (s.mapLeveledPartitionParty fun x => x.add LeveledPartitionParty.zero) = s := by simp only [leveledPartitionParty_add_zero, Sys.mapLeveledPartitionParty]
  have hv : (s.mapLeveledPartitionParty fun x => x.add x').Valid (Local (I' ∪ I₂) E) := ⟨fun i => local_add (hs.1 i) hx', hs.2⟩
  rw [hzero] at h0
  exact sub_eq_zero.1 (tendsto_nhds_unique ((Φ.tendsto_q (valid_sum hv hs')).sub (Φ.tendsto_q (valid_sum hs hs')))
    (h0.mono_left (Ultrafilter.of_le _)))

end AbcFoundations.Tiling
