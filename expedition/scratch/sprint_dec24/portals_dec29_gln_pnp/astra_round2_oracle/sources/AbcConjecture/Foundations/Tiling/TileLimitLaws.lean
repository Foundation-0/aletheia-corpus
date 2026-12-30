module

public import AbcConjecture.Foundations.Tiling.TileLimitDefs
import AbcConjecture.Foundations.Tiling.TileLaws.ColumnMaps
import AbcConjecture.Foundations.Tiling.TileLaws.Limit

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AbcFoundations.Tiling
open TileLaws TileContexts
variable {F : Flat} {I : Finset Bit} {E : Finset ℝ}

theorem Local.move {x : LeveledPartitionParty Bit} (hx : Local I E x) {g : Equiv.Perm (Omega Bit)} (hg : Renaming g I) :
    Local I E (x.move g) := local_move hx hg

section aux
variable {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']

private theorem tileVal_le {φ : IntegralFunctional (TileParty E)} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {j : ℕ} {L c : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → tileWeightedValue φ s' I j ≤ tileWeightedValue φ s I j + c) :
    tileVal φ s' I j L ≤ tileVal φ s I j L + Fintype.card ρ * c := by
  rw [tileVal, tileVal, hc, ← mul_add]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact mul_le_mul_of_nonneg_left (by linarith [h hρ]) (Nat.cast_nonneg _)

private theorem tileVal_eq {φ : IntegralFunctional (TileParty E)} {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} {j : ℕ} {L : ℝ}
    (hc : Fintype.card ρ' = Fintype.card ρ) (h : Nonempty ρ → tileWeightedValue φ s' I j = tileWeightedValue φ s I j) :
    tileVal φ s' I j L = tileVal φ s I j L := by
  rw [tileVal, tileVal, hc]
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · simp
  · exact congrArg (fun a => _ * (a - _)) (h hρ)

private theorem tileWeightedValue_eq_tileVal [Nonempty ρ] (φ : IntegralFunctional (TileParty E)) (s : Sys Bit ρ κ) (j : ℕ) (L : ℝ) : tileWeightedValue φ s I j =
    tileVal φ s I j L / Fintype.card ρ + L * (Real.log (Fintype.card ρ) + Lam I j) := by
  rw [tileVal, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), sub_add_cancel]

variable [DecidableEq ρ] [DecidableEq ρ'] (Φ : TileFun F I E)

private theorem TileFun.q_of_isEmpty [IsEmpty ρ] {s : Sys Bit ρ κ} (hs : s.Valid (Local I E)) : Φ.q s = 0 :=
  eq_of_stages (Φ.tendsto_q hs) tendsto_const_nhds (.of_forall fun _ => by simp [tileVal])

private theorem TileFun.q_sum_of_isEmpty {s : Sys Bit ρ κ} {s' : Sys Bit ρ' κ'} (hs : s.Valid (Local I E))
    (hs' : s'.Valid (Local I E)) (h : IsEmpty ρ ∨ IsEmpty ρ') : Φ.q (s.sum s') = Φ.q s + Φ.q s' := by
  rcases h with h | h
  · rw [Φ.q_of_isEmpty hs, zero_add]
    refine eq_of_stages (Φ.tendsto_q (valid_sum hs hs')) (Φ.tendsto_q hs')
      ((eventually_stages #I).mono fun p hp => tileVal_eq (by simp) fun _ => ?_)
    rw [← tileWeightedValue_blocks_right _ s (ne_zero_of_valid hs') hp.2, ← Subsingleton.elim s.v 0]
    rfl
  · rw [Φ.q_of_isEmpty hs', add_zero]
    refine eq_of_stages (Φ.tendsto_q (valid_sum hs hs')) (Φ.tendsto_q hs)
      ((eventually_stages #I).mono fun p hp => tileVal_eq (by simp) fun _ => ?_)
    rw [← tileWeightedValue_blocks_left _ s' (ne_zero_of_valid hs) hp.2, ← Subsingleton.elim s'.v 0]
    rfl

end aux

namespace TileFun
variable (Φ : TileFun F I E)

theorem q_mono : LawMono I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' p p' q hs hs' h h' hv hq
  have hc : Fintype.card ρ' = Fintype.card ρ := by
    have := Matrix.trace_mul_comm p p'
    rwa [h, h', Matrix.trace_one, Matrix.trace_one, Nat.cast_inj] at this
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · have : IsEmpty ρ' := Fintype.card_eq_zero_iff.1 (hc.trans Fintype.card_eq_zero)
    exact ((Φ.q_of_isEmpty hs').trans (Φ.q_of_isEmpty hs).symm).le
  have : Nonempty ρ' := Fintype.card_pos_iff.1 (hc ▸ Fintype.card_pos)
  obtain ⟨K, hK⟩ := exists_base_bound Φ (levels_pos hs)
  refine le_of_stages (Φ.tendsto_q hs') (Φ.tendsto_q hs) (Fintype.card ρ * (Real.log (Fintype.card κ') * K)) 0
    ((eventually_stages #I).mono fun r hr => ?_)
  rw [zero_div, add_zero, mul_assoc, mul_assoc]
  refine tileVal_le hc fun _ => (tileWeightedValue_le_add_log_card _ p q hv hq (ne_zero_of_valid hs) (ne_zero_of_valid hs') hr.2).trans ?_
  linarith [mul_le_mul_of_nonneg_left (hK r) (Real.log_natCast_nonneg (Fintype.card κ'))]

theorem q_tri : LawTri I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s u s' hs hs' hu
  have hsum := valid_sum hs hs'
  refine le_of_tendsto_of_tendsto (Φ.tendsto_q hsum) (Φ.tendsto_q hu)
    (((eventually_stages #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  simpa using tileVal_le (c := 0) rfl fun _ =>
    (tileWeightedValue_sum_le_block (Φ.Φ p) s u s' (ne_zero_of_valid hsum) hp.2).trans_eq (add_zero _).symm

theorem q_move : LawMove I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' g hs hs' hg
  have hm : (s.mapLeveledPartitionParty (LeveledPartitionParty.move g)).Valid (Local I E) := ⟨fun i => (hs.1 i).move hg, hs.2⟩
  refine eq_of_stages (Φ.tendsto_q (valid_sum hm hs')) (Φ.tendsto_q (valid_sum hs hs'))
    ((eventually_stages #I).mono fun p hp => tileVal_eq rfl fun hρ => tileWeightedValue_move _ s s' hg ?_ hp.2)
  rcases nonempty_sum.1 hρ with _ | _
  exacts [.inl (ne_zero_of_valid hs), .inr (ne_zero_of_valid hs')]

theorem q_sub : LawSub I E Φ.q := by
  intro ρ κ ρ' κ' _ _ _ _ _ _ s s' hs hs'
  by_cases hρ : IsEmpty ρ ∨ IsEmpty ρ'
  · exact (Φ.q_sum_of_isEmpty hs hs' hρ).le
  obtain ⟨_, _⟩ : Nonempty ρ ∧ Nonempty ρ' := by simpa [not_or] using hρ
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  obtain ⟨K', hK'⟩ := Φ.bdd s' hs'
  obtain ⟨C, hC⟩ := exists_G_bound Φ (levels_pos hs)
  set B : ℝ := Fintype.card ρ + Fintype.card ρ'
  have hb : (1 : ℝ) ≤ Fintype.card ρ := Nat.one_le_cast.2 Fintype.card_pos
  have hb' : (1 : ℝ) ≤ Fintype.card ρ' := Nat.one_le_cast.2 Fintype.card_pos
  have hB : 0 ≤ B * Real.log B := mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  refine le_of_stages (Φ.tendsto_q (valid_sum hs hs')) ((Φ.tendsto_q hs).add (Φ.tendsto_q hs'))
    (B * Real.log B * C) (2 * max K K' ^ 2) ?_
  filter_upwards [eventually_stages #I, hK, hK', tendsto_height.eventually_ge_atTop (max K K')] with p hp h1 h2 hL
  have hL0 : (0 : ℝ) < p.1 := Nat.cast_pos.2 hp.1
  obtain ⟨hG, hG'⟩ := hC p hp.1
  have h := exp_tileWeightedValue_sum_le (Φ.Φ p) (ne_zero_of_valid hs) (ne_zero_of_valid hs') hp.2 (hL0.trans_le hG)
  rw [tileWeightedValue_eq_tileVal _ s _ p.1, tileWeightedValue_eq_tileVal _ s' _ p.1] at h
  have h3 := expand_sum hL0 hG hL hb hb' (h1.trans (le_max_left ..)) (h2.trans (le_max_right ..)) h
  rw [tileVal, Fintype.card_sum, Nat.cast_add]
  linarith [mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hG') hB]

theorem q_double : LawDouble I E Φ.q := by
  intro ρ κ _ _ _ s hs
  refine le_antisymm ((Φ.q_sub s s hs hs).trans_eq (two_mul _).symm) ?_
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · exact ((Φ.q_sum_of_isEmpty hs hs (.inl hρ)).trans (two_mul _).symm).ge
  obtain ⟨C, hC⟩ := exists_G_bound Φ (levels_pos hs)
  refine le_of_tendsto_of_tendsto ((Φ.tendsto_q hs).const_mul 2) (Φ.tendsto_q (valid_sum hs hs))
    (((eventually_stages #I).mono fun p hp => ?_).filter_mono (Ultrafilter.of_le _))
  have hb : (0 : ℝ) < Fintype.card ρ := Nat.cast_pos.2 Fintype.card_pos
  have h := tileWeightedValue_sum_self (Φ.Φ p) (ne_zero_of_valid hs) hp.2
  have h2 := mul_le_mul_of_nonneg_left (hC p hp.1).1 (mul_nonneg hb.le (Real.log_nonneg one_le_two))
  rw [tileWeightedValue, tileWeightedValue, g_univ Φ hp.1] at h
  simp only [tileVal, h, Fintype.card_sum, ← two_mul, Nat.cast_mul, Nat.cast_ofNat, Real.log_mul two_ne_zero hb.ne']
  linarith

theorem q_prime {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (h : ∀ p : ℕ × ℕ, 0 < p.1 → ∀ {X : TileParty E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), T ≠ 0 →
      (Φ.Φ p).val ((ℓ : ℚ) • T) = (Φ.Φ p).val T - 1) : LawPrime I E Φ.q ℓ := by
  intro ρ κ _ _ _ _ s i hs hs'
  exact eq_of_stages (Φ.tendsto_q hs') (Φ.tendsto_q hs) ((eventually_stages #I).mono fun p hp =>
    tileVal_eq rfl fun _ => tileWeightedValue_mulCol _ s i ℓ (Nat.cast_ne_zero.2 hℓ) (h p hp.1) (ne_zero_of_valid hs)
      (ne_zero_of_valid hs') hp.2)

end TileFun
end AbcFoundations.Tiling
