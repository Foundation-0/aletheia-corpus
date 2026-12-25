import Conjectures.GrekosTypicalOrder.RichInf
import Conjectures.GrekosTypicalOrder.UniqueThin
import Conjectures.GrekosTypicalOrder.Superlog

/-!
# Auxiliary lemmas for adding a mark
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem Gf_mono {Δ Δ' : ℕ} (h : Δ ≤ Δ') (s : ℕ) : Gf Δ s ≤ Gf Δ' s := by
  unfold Gf
  have h1 : (Δ + 1) ^ 2 ≤ (Δ' + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : 2 ^ (2 * Δ + 2) ≤ 2 ^ (2 * Δ' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  gcongr

/-- Dropping the elements `≤ a` of an infinite rich set costs `a + 1` pairs. -/
theorem richI_drop_low {W : Set ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (h : RichI W ok lo Ex f) (a : ℕ) :
    RichI {w | w ∈ W ∧ a < w} ok lo Ex (fun k s => f k s - (a + 1)) := by
  intro k i hi j hj s h1 h3 h4 h5
  have hh := h k i hi j hj s h1 h3 h4 h5
  unfold PairCntS PairCnt at hh ⊢
  dsimp only
  have hsub : ((tr W s).filter (fun u => u ≡ i [MOD k] ∧ s - u ∈ tr W s ∧
      s - u ≡ j [MOD k] ∧ u < s - u)) ⊆
      ((tr {w | w ∈ W ∧ a < w} s).filter (fun u => u ≡ i [MOD k] ∧
        s - u ∈ tr {w | w ∈ W ∧ a < w} s ∧ s - u ≡ j [MOD k] ∧ u < s - u)) ∪ range (a + 1) := by
    intro u hu
    simp only [mem_filter, mem_tr, mem_union, mem_range] at hu ⊢
    obtain ⟨⟨hu1, hu2⟩, hu3, ⟨hu4, hu5⟩, hu6, hu7⟩ := hu
    by_cases hua : u ≤ a
    · right; omega
    · left
      exact ⟨⟨hu1, hu2, by omega⟩, hu3, ⟨hu4, hu5, by omega⟩, hu6, hu7⟩
  have := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_range] at this
  omega

/-- Adding a very large element to a finite set keeps uniqueness at the old marks. -/
theorem uniqueAt_insert_old {E : Finset ℕ} {M a x : ℕ} (hE : ∀ e ∈ E, e ≤ M) (ha : 2 * M < a)
    (hx : x ∈ E) (hu : UniqueAt (E : Set ℕ) x) : UniqueAt ((insert a E : Finset ℕ) : Set ℕ) x := by
  intro a' ha' u hu' v hv heq
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha' hu' hv
  have hxM := hE x hx
  rcases ha' with rfl | ha' <;> rcases hu' with rfl | hu' <;> rcases hv with rfl | hv
  · omega
  · omega
  · omega
  · have := hE u hu'; have := hE v hv; omega
  · have := hE a' ha'; omega
  · have := hE a' ha'; omega
  · have := hE a' ha'; omega
  · exact hu a' ha' u hu' v hv heq

/-- Uniqueness at the new mark. -/
theorem uniqueAt_insert_new {E : Finset ℕ} {M a : ℕ} (hE : ∀ e ∈ E, e ≤ M) (ha : 2 * M < a) :
    UniqueAt ((insert a E : Finset ℕ) : Set ℕ) a := by
  intro a' ha' u hu' v hv heq
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha' hu' hv
  rcases hu' with rfl | hu'
  · exact Or.inl rfl
  rcases hv with rfl | hv
  · exact Or.inr rfl
  exfalso
  have := hE u hu'; have := hE v hv; omega

theorem superlog_dominates {f : ℕ → ℕ} (hf : Superlog f) (c Δ : ℕ) :
    ∃ T, ∀ s, T ≤ s → c + Gf Δ s ≤ f s := by
  obtain ⟨L2, hL2⟩ := hf 2
  set K := 6 * (Δ + 1) ^ 2 * 2 ^ (2 * Δ + 2) with hK
  refine ⟨max L2 (2 ^ (c + K)), fun s hs => ?_⟩
  have hs1 : L2 ≤ s := (le_max_left _ _).trans hs
  have hs2 : 2 ^ (c + K) ≤ s := (le_max_right _ _).trans hs
  have hlog : c + K ≤ Nat.log 2 s := Nat.le_log_of_pow_le (by norm_num) hs2
  have hG : Gf Δ s = K * (Nat.log 2 s + 1) := by unfold Gf; rw [hK]; ring
  have := hL2 s hs1
  rw [hG]
  set l := Nat.log 2 s + 1 with hl
  have : c + K * l ≤ l ^ 2 := by nlinarith
  omega

theorem card_tr_le (V : Set ℕ) (H : ℕ) : (tr V H).card ≤ H + 1 := by
  unfold tr
  exact (card_filter_le _ _).trans (by simp)

end GrekosTypicalOrder
