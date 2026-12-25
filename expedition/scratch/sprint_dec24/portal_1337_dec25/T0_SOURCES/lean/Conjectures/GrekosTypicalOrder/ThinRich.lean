import Conjectures.GrekosTypicalOrder.Rich

/-!
# Thinning keeps richness (`pairs.md`, thinning lemma, finite form)
-/

namespace GrekosTypicalOrder

open Finset Classical

/-- The specifications `(k, i, j)`, `i, j < k`, `k ∈ Ks`. -/
def specs (Ks : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Ks.biUnion (fun k => (range k ×ˢ range k).image (fun ij => (k, ij.1, ij.2)))

theorem card_specs_le (Ks : Finset ℕ) : (specs Ks).card ≤ ∑ k ∈ Ks, k * k := by
  unfold specs
  refine (card_biUnion_le).trans (sum_le_sum fun k _ => ?_)
  refine card_image_le.trans ?_
  rw [card_product, card_range]

theorem mem_specs {Ks : Finset ℕ} {k i j : ℕ} (hk : k ∈ Ks) (hi : i < k) (hj : j < k) :
    (k, i, j) ∈ specs Ks := by
  unfold specs
  rw [mem_biUnion]
  exact ⟨k, hk, mem_image.2 ⟨(i, j), by simp [hi, hj], rfl⟩⟩

/-- **Thinning a rich set.**  Remove the single vertices `Del`, forbid sums in `Zs` and
differences in `Ds` (`0 ∉ Ds`); the result is again rich, with the pair count divided by the
group size and diminished by the deleted pairs. -/
theorem thin_rich_ref {V : Finset ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {Ks : Finset ℕ} {lo hi : ℕ}
    {Ex : Finset ℕ} {f : ℕ → ℕ → ℕ} (hV : Rich V ok lo hi Ex f) (hok : ∀ k i j s, ok k i j s → k ∈ Ks) (Zs Ds Del : Finset ℕ) (h0 : 0 ∉ Ds)
    (hZ : ∀ z ∈ Zs, ∀ v ∈ V \ Del, 2 * v ≠ z)
    (hlo : (∑ k ∈ Ks, k * k) + 2 ≤ lo) :
    ∃ I : Finset ℕ, I ⊆ V \ Del ∧
      (∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds) ∧
      Rich I ok lo hi (Ex ∪ Zs)
        (fun k s => (f k s - 2 * (Del.filter (fun w => w ≤ s)).card -
          (Ds.filter (fun w => w ≤ s)).card) / Gf (Zs.card + 2 * Ds.card) s) := by
  set T : Finset ℕ := V \ Del with hT
  let Adj : ℕ → ℕ → Prop := fun u w => u + w ∈ Zs ∨ u - w ∈ Ds ∨ w - u ∈ Ds
  let Nb : ℕ → Finset ℕ := fun u => T.filter (fun w => Adj u w)
  set Δ := Zs.card + 2 * Ds.card with hΔ
  have hdeg : ∀ v ∈ T, ((Nb v).filter (fun x => x ∈ T)).card ≤ Δ := by
    intro v _
    have hsub : (Nb v).filter (fun x => x ∈ T) ⊆
        Zs.image (fun z => z - v) ∪ Ds.image (fun δ => v + δ) ∪ Ds.image (fun δ => v - δ) := by
      intro w hw
      simp only [Nb, mem_filter, Adj] at hw
      obtain ⟨⟨_, h⟩, _⟩ := hw
      simp only [mem_union, mem_image]
      rcases h with h | h | h
      · left; left; exact ⟨_, h, by omega⟩
      · right
        have : 0 < v - w := Nat.pos_of_ne_zero (fun e => h0 (e ▸ h))
        exact ⟨_, h, by omega⟩
      · left; right
        have : 0 < w - v := Nat.pos_of_ne_zero (fun e => h0 (e ▸ h))
        exact ⟨_, h, by omega⟩
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (Zs.image (fun z => z - v) ∪ Ds.image (fun δ => v + δ)).card +
          (Ds.image (fun δ => v - δ)).card := card_union_le _ _
      _ ≤ (Zs.image (fun z => z - v)).card + (Ds.image (fun δ => v + δ)).card +
          (Ds.image (fun δ => v - δ)).card := by
            have := card_union_le (Zs.image (fun z => z - v)) (Ds.image (fun δ => v + δ)); omega
      _ ≤ Zs.card + Ds.card + Ds.card := by
            have := card_image_le (s := Zs) (f := fun z => z - v)
            have := card_image_le (s := Ds) (f := fun δ => v + δ)
            have := card_image_le (s := Ds) (f := fun δ => v - δ)
            omega
      _ = Δ := by omega
  have hirr : ∀ v ∈ T, v ∉ Nb v := by
    intro v hv h
    simp only [Nb, mem_filter, Adj] at h
    rcases h.2 with h | h | h
    · exact hZ _ h v hv (by omega)
    · exact h0 (by simpa using h)
    · exact h0 (by simpa using h)
  have hsymm : ∀ u ∈ T, ∀ v ∈ T, v ∈ Nb u → u ∈ Nb v := by
    intro u hu v hv h
    simp only [Nb, mem_filter, Adj] at h ⊢
    refine ⟨hu, ?_⟩
    rcases h.2 with h | h | h
    · left; rwa [add_comm]
    · right; right; exact h
    · right; left; exact h
  -- targets
  let Sums : Finset ℕ := ((Icc lo hi).filter (fun s => s ∉ Ex ∪ Zs))
  let Idx : Finset (ℕ × ℕ × ℕ × ℕ) := ((Sums ×ˢ specs Ks).filter
    (fun t : ℕ × ℕ × ℕ × ℕ => ok t.2.1 t.2.2.1 t.2.2.2 t.1 ∧ t.1 ≡ t.2.2.1 + t.2.2.2 [MOD t.2.1])).image
      (fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2))
  have hIdx : ∀ s k i j, (s, k, i, j) ∈ Idx ↔
      (s ∈ Sums ∧ (k, i, j) ∈ specs Ks ∧ ok k i j s ∧ s ≡ i + j [MOD k]) := by
    intro s k i j
    simp only [Idx, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨a, b, c, e⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
      exact ⟨h1, h2, h3.1, h3.2⟩
    · rintro ⟨h1, h2, h3, h3'⟩
      exact ⟨(s, k, i, j), ⟨⟨h1, h2⟩, h3, h3'⟩, rfl⟩
  let U : ℕ × ℕ × ℕ × ℕ → Finset ℕ := fun t =>
    ((V.filter (fun u => u ≡ t.2.2.1 [MOD t.2.1] ∧ t.1 - u ∈ V ∧
      t.1 - u ≡ t.2.2.2 [MOD t.2.1] ∧ u < t.1 - u)).filter
      (fun u => u ∉ Del ∧ t.1 - u ∉ Del ∧ t.1 - 2 * u ∉ Ds))
  have hUcard : ∀ t, PairCnt V t.2.1 t.2.2.1 t.2.2.2 t.1 - 2 * (Del.filter (fun w => w ≤ t.1)).card -
      (Ds.filter (fun w => w ≤ t.1)).card ≤
      (U t).card := by
    intro t
    set A := V.filter (fun u => u ≡ t.2.2.1 [MOD t.2.1] ∧ t.1 - u ∈ V ∧
      t.1 - u ≡ t.2.2.2 [MOD t.2.1] ∧ u < t.1 - u) with hA
    have hsplit := card_filter_add_card_filter_not (s := A)
      (fun u => u ∉ Del ∧ t.1 - u ∉ Del ∧ t.1 - 2 * u ∉ Ds)
    have hbad : A.filter (fun u => ¬ (u ∉ Del ∧ t.1 - u ∉ Del ∧ t.1 - 2 * u ∉ Ds)) ⊆
        Del.filter (fun w => w ≤ t.1) ∪ (Del.filter (fun w => w ≤ t.1)).image (fun w => t.1 - w) ∪
          (Ds.filter (fun w => w ≤ t.1)).image (fun δ => (t.1 - δ) / 2) := by
      intro u hu
      simp only [hA, mem_filter] at hu
      obtain ⟨⟨_, _, _, _, hlt⟩, hn⟩ := hu
      simp only [mem_union, mem_image]
      by_cases h1 : u ∈ Del
      · left; left; exact mem_filter.2 ⟨h1, by omega⟩
      by_cases h2 : t.1 - u ∈ Del
      · left; right; exact ⟨_, mem_filter.2 ⟨h2, by omega⟩, by omega⟩
      · have h3 : t.1 - 2 * u ∈ Ds := by
          by_contra h3; exact hn ⟨h1, h2, h3⟩
        right; exact ⟨_, mem_filter.2 ⟨h3, by omega⟩, by omega⟩
    have hbc : (A.filter (fun u => ¬ (u ∉ Del ∧ t.1 - u ∉ Del ∧ t.1 - 2 * u ∉ Ds))).card ≤
        (Del.filter (fun w => w ≤ t.1)).card + (Del.filter (fun w => w ≤ t.1)).card +
          (Ds.filter (fun w => w ≤ t.1)).card := by
      set D1 := Del.filter (fun w => w ≤ t.1)
      set D2 := Ds.filter (fun w => w ≤ t.1)
      calc _ ≤ _ := card_le_card hbad
        _ ≤ (D1 ∪ D1.image (fun w => t.1 - w)).card +
            (D2.image (fun δ => (t.1 - δ) / 2)).card := card_union_le _ _
        _ ≤ D1.card + (D1.image (fun w => t.1 - w)).card +
            (D2.image (fun δ => (t.1 - δ) / 2)).card := by
            have := card_union_le D1 (D1.image (fun w => t.1 - w)); omega
        _ ≤ D1.card + D1.card + D2.card := by
            have := card_image_le (s := D1) (f := fun w => t.1 - w)
            have := card_image_le (s := D2) (f := fun δ => (t.1 - δ) / 2)
            omega
    simp only [U, PairCnt, hA] at hsplit hbc ⊢
    omega
  have hmemU : ∀ t ∈ Idx, ∀ u ∈ U t, u ∈ T ∧ t.1 - u ∈ T ∧ u < t.1 - u ∧ t.1 - u ∉ Nb u := by
    rintro ⟨s, k, i, j⟩ ht u hu
    obtain ⟨hs, _, _, _⟩ := (hIdx s k i j).1 ht
    simp only [Sums, mem_filter, mem_Icc] at hs
    obtain ⟨_, hs2⟩ := hs
    simp only [U, mem_filter] at hu
    obtain ⟨⟨huV, _, hsuV, _, hlt⟩, hDel1, hDel2, hDs⟩ := hu
    refine ⟨?_, ?_, hlt, ?_⟩
    · simp only [hT, mem_sdiff]; exact ⟨huV, hDel1⟩
    · simp only [hT, mem_sdiff]; exact ⟨hsuV, hDel2⟩
    · intro h
      simp only [Nb, mem_filter, Adj] at h
      rcases h.2 with h | h | h
      · exact hs2 (mem_union_right _ (by rwa [show u + (s - u) = s by omega] at h))
      · exact h0 (by rwa [show u - (s - u) = 0 by omega] at h)
      · exact hDs (by rwa [show s - u - u = s - 2 * u by omega] at h)
  have hmult : ∀ s, (Idx.filter (fun t => t.1 = s)).card ≤ ∑ k ∈ Ks, k * k := by
    intro s
    refine le_trans ?_ (card_specs_le Ks)
    refine card_le_card_of_injOn (fun t => t.2) ?_ ?_
    · intro t ht
      simp only [coe_filter] at ht
      obtain ⟨a, b, c, e⟩ := t
      simp only [mem_coe]
      exact ((hIdx a b c e).1 ht.1).2.1
    · intro t ht t' ht' h
      simp only [coe_filter] at ht ht'
      obtain ⟨a, b, c, e⟩ := t
      obtain ⟨a', b', c', e'⟩ := t'
      simp only [Prod.mk.injEq] at h ht ht' ⊢
      exact ⟨ht.2.trans ht'.2.symm, h⟩
  obtain ⟨I, hIT, hIind, hIcov⟩ := exists_independent_many_log_ix T Nb Δ hdeg hirr hsymm Idx
    (fun t => t.1) U (∑ k ∈ Ks, k * k) hmult (by
      rintro ⟨s, k, i, j⟩ ht
      obtain ⟨hs, _, _, _⟩ := (hIdx s k i j).1 ht
      simp only [Sums, mem_filter, mem_Icc] at hs
      exact hlo.trans hs.1.1) hmemU
  refine ⟨I, hIT, ?_, ?_⟩
  · intro u hu v hv
    have := hIind u hu v hv
    simp only [Nb, mem_filter, Adj, not_and, not_or] at this
    have h := this (hIT hv)
    exact ⟨h.1, h.2.2⟩
  · intro k i hi j hj s hs1 hs2 hs3 hs4 hs5
    have hk := hok k i j s hs4
    have hsS : s ∈ Sums := by
      simp only [Sums, mem_filter, mem_Icc]
      exact ⟨⟨hs1, hs2⟩, hs3⟩
    have ht : (s, k, i, j) ∈ Idx := (hIdx s k i j).2 ⟨hsS, mem_specs hk hi hj, hs4, hs5⟩
    have hc := hIcov (s, k, i, j) ht
    have hV' := hV k i hi j hj s hs1 hs2 (fun h => hs3 (mem_union_left _ h)) hs4 hs5
    refine le_trans (Nat.div_le_div_right ?_) (le_trans hc ?_)
    · have := hUcard (s, k, i, j)
      simp only at this
      exact le_trans (Nat.sub_le_sub_right (Nat.sub_le_sub_right hV' _) _) this
    · apply card_le_card_of_injOn (fun u => u)
      · intro u hu
        simp only [coe_filter, mem_filter, U] at hu ⊢
        obtain ⟨⟨⟨huV, h1, h2, h3, h4⟩, _⟩, hI1, hI2⟩ := hu
        exact ⟨hI1, h1, hI2, h3, h4⟩
      · intro a _ b _ h; exact h

/-- **Thinning a rich set** (coarse form): the losses are counted globally. -/
theorem thin_rich {V : Finset ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {Ks : Finset ℕ} {lo hi : ℕ}
    {Ex : Finset ℕ} {f : ℕ → ℕ → ℕ} (hV : Rich V ok lo hi Ex f)
    (hok : ∀ k i j s, ok k i j s → k ∈ Ks) (Zs Ds Del : Finset ℕ) (h0 : 0 ∉ Ds)
    (hZ : ∀ z ∈ Zs, ∀ v ∈ V \ Del, 2 * v ≠ z)
    (hlo : (∑ k ∈ Ks, k * k) + 2 ≤ lo) :
    ∃ I : Finset ℕ, I ⊆ V \ Del ∧
      (∀ u ∈ I, ∀ v ∈ I, u + v ∉ Zs ∧ v - u ∉ Ds) ∧
      Rich I ok lo hi (Ex ∪ Zs)
        (fun k s => (f k s - 2 * Del.card - Ds.card) / Gf (Zs.card + 2 * Ds.card) s) := by
  obtain ⟨I, h1, h2, h3⟩ := thin_rich_ref hV hok Zs Ds Del h0 hZ hlo
  refine ⟨I, h1, h2, h3.mono subset_rfl (fun _ _ _ _ h => h) le_rfl le_rfl subset_rfl ?_⟩
  intro k s
  refine Nat.div_le_div_right ?_
  have := card_le_card (filter_subset (fun w => w ≤ s) Del)
  have := card_le_card (filter_subset (fun w => w ≤ s) Ds)
  omega

end GrekosTypicalOrder
