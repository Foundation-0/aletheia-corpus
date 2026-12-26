import Conjectures.GrekosTypicalOrder.ThinRichK
import Conjectures.GrekosTypicalOrder.ThinRichInf

/-!
# Thinning an infinite rich set, thresholds depending on the modulus
-/

namespace GrekosTypicalOrder

open Finset Classical

/-- Thinning for an infinite rich set. -/
theorem thin_rich_infinite_refK {V : Set ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo : ℕ}
    {Ex : Finset ℕ} {f : ℕ → ℕ → ℕ} (hV : RichI V ok lo Ex f)
    (hth : ∀ k i j s, ok k i j s → 4 * k ^ 4 + 2 ≤ s) (Zs Ds Del : Finset ℕ) (h0 : 0 ∉ Ds)
    (hZ : ∀ z ∈ Zs, ∀ v ∈ V, v ∉ Del → 2 * v ≠ z) :
    ∃ I : Set ℕ, I ⊆ V \ (Del : Set ℕ) ∧
      (∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds) ∧
      RichI I ok lo (Ex ∪ Zs)
        (fun k s => (f k s - 2 * (Del.filter (fun w => w ≤ s)).card -
          (Ds.filter (fun w => w ≤ s)).card) / Gf (Zs.card + 2 * Ds.card) s) := by
  let f' : ℕ → ℕ → ℕ := fun k s => (f k s - 2 * (Del.filter (fun w => w ≤ s)).card -
    (Ds.filter (fun w => w ≤ s)).card) / Gf (Zs.card + 2 * Ds.card) s
  let P : ℕ → Set ℕ → Prop := fun H J =>
    (∀ x ∈ J, x ≤ H → x ∈ V ∧ x ∉ Del) ∧
    (∀ u ∈ J, ∀ v ∈ J, u ≤ H → v ≤ H → u + v ∉ Zs ∧ v - u ∉ Ds) ∧
    Rich (tr J H) ok lo H (Ex ∪ Zs) f'
  have hloc : ∀ H J J', (∀ x ≤ H, x ∈ J ↔ x ∈ J') → P H J → P H J' := by
    intro H J J' hag ⟨h1, h2, h3⟩
    have htr : tr J H = tr J' H := by
      ext x; rw [mem_tr, mem_tr]
      constructor
      · rintro ⟨a, b⟩; exact ⟨a, (hag x a).1 b⟩
      · rintro ⟨a, b⟩; exact ⟨a, (hag x a).2 b⟩
    refine ⟨fun x hx hxH => h1 x ((hag x hxH).2 hx) hxH, fun u hu v hv huH hvH =>
      h2 u ((hag u huH).2 hu) v ((hag v hvH).2 hv) huH hvH, ?_⟩
    rw [← htr]; exact h3
  have hmono : ∀ H H' J, H ≤ H' → P H' J → P H J := by
    intro H H' J hH ⟨h1, h2, h3⟩
    refine ⟨fun x hx hxH => h1 x hx (hxH.trans hH), fun u hu v hv huH hvH =>
      h2 u hu v hv (huH.trans hH) (hvH.trans hH), ?_⟩
    intro k i hi j hj s hs1 hs2 hs3 hs4 hs5
    have := h3 k i hi j hj s hs1 (hs2.trans hH) hs3 hs4 hs5
    rw [PairCnt_tr J k i j (hs2.trans hH)] at this
    rw [PairCnt_tr J k i j hs2]
    exact this
  have hex : ∀ H, ∃ J, P H J := by
    intro H
    have hVH : Rich (tr V H) ok lo H Ex f := rich_tr_of_richI hV H
    obtain ⟨I, hIsub, hIind, hIrich⟩ := thin_rich_refK hVH hth Zs Ds Del h0
      (fun z hz v hv => hZ z hz v (mem_tr.1 (mem_sdiff.1 hv).1).2 (mem_sdiff.1 hv).2)
    have hItr : tr (I : Set ℕ) H = I := by
      ext x; rw [mem_tr]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h
        have := (mem_tr.1 (mem_sdiff.1 (hIsub h)).1)
        exact ⟨this.1, h⟩
    refine ⟨(I : Set ℕ), fun x hx _ => ?_, fun u hu v hv _ _ => hIind u hu v hv, ?_⟩
    · have hx' := hIsub hx
      exact ⟨(mem_tr.1 (mem_sdiff.1 hx').1).2, (mem_sdiff.1 hx').2⟩
    · rw [hItr]; exact hIrich
  obtain ⟨I, hI⟩ := konig P hloc hmono hex
  refine ⟨I, fun x hx => ?_, fun u hu v hv => ?_, ?_⟩
  · have := (hI x).1 x hx le_rfl
    exact ⟨this.1, this.2⟩
  · exact (hI (max u v)).2.1 u hu v hv (le_max_left _ _) (le_max_right _ _)
  · intro k i hi j hj s h1 h2 h3 h4
    exact (hI s).2.2 k i hi j hj s h1 le_rfl h2 h3 h4


/-- Coarse form of `thin_rich_infinite_refK`. -/
theorem thin_rich_infiniteK {V : Set ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo : ℕ}
    {Ex : Finset ℕ} {f : ℕ → ℕ → ℕ} (hV : RichI V ok lo Ex f)
    (hth : ∀ k i j s, ok k i j s → 4 * k ^ 4 + 2 ≤ s) (Zs Ds Del : Finset ℕ) (h0 : 0 ∉ Ds)
    (hZ : ∀ z ∈ Zs, ∀ v ∈ V, v ∉ Del → 2 * v ≠ z) :
    ∃ I : Set ℕ, I ⊆ V \ (Del : Set ℕ) ∧
      (∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds) ∧
      RichI I ok lo (Ex ∪ Zs)
        (fun k s => (f k s - 2 * Del.card - Ds.card) / Gf (Zs.card + 2 * Ds.card) s) := by
  obtain ⟨I, h1, h2, h3⟩ := thin_rich_infinite_refK hV hth Zs Ds Del h0 hZ
  refine ⟨I, h1, h2, ?_⟩
  intro k i hi j hj s hs1 hs3 hs4 hs5
  refine le_trans (Nat.div_le_div_right ?_) (h3 k i hi j hj s hs1 hs3 hs4 hs5)
  have := card_le_card (filter_subset (fun w => w ≤ s) Del)
  have := card_le_card (filter_subset (fun w => w ≤ s) Ds)
  omega

end GrekosTypicalOrder
