import Conjectures.GrekosTypicalOrder.RichGen

/-!
# Richness: union of families, tagged windows, allowed residue sets
-/

namespace GrekosTypicalOrder

open Finset Classical

theorem PairCnt_mono {V V' : Finset ℕ} (h : V ⊆ V') (k i j s : ℕ) :
    PairCnt V k i j s ≤ PairCnt V' k i j s := by
  apply card_le_card
  intro u hu
  simp only [mem_filter] at hu ⊢
  exact ⟨h hu.1, hu.2.1, h hu.2.2.1, hu.2.2.2.1, hu.2.2.2.2⟩

/-- Tagged specifications: modulus `m * k0`, residues whose reduction mod `m` lies in `A`. -/
def okTag (Ks : Finset ℕ) (m : ℕ) (A : Finset ℕ) (q c : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k i j s => (∃ k0 ∈ Ks, k = m * k0) ∧ i % m ∈ A ∧ j % m ∈ A ∧ s ≡ 2 * c [MOD q]

theorem rich_window_tag {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (A : Finset ℕ) (c J Y : ℕ)
    (Ks : Finset ℕ) (B : ℕ)
    (hKs : ∀ k0 ∈ Ks, 0 < k0 ∧ Nat.Coprime q (m * k0) ∧ q * (m * k0) ≤ B) :
    Rich ((Ico J (Y + 1)).filter (fun x => x ≡ c [MOD q] ∧ x % m ∈ A))
      (okTag Ks m A q c) (2 * J) (Y + J) ∅ (fun _ s => ((s + 1) / 2 - J) / B) := by
  intro k i hi j hj s h1 h2 _ ⟨⟨k0, hk0, hk⟩, hiA, hjA, hs1⟩ hs2
  obtain ⟨hk0p, hcop, hB⟩ := hKs k0 hk0
  subst hk
  set L := ((s + 1) / 2 - J) / (q * (m * k0)) with hL
  have hkpos : 0 < m * k0 := Nat.mul_pos hm hk0p
  have hfB : ((s + 1) / 2 - J) / B ≤ L := Nat.div_le_div_left hB (Nat.mul_pos hq hkpos)
  refine hfB.trans ?_
  have hc := le_card_pairs_class hq hkpos hcop c i J L
  refine hc.trans (card_le_card ?_)
  intro u hu
  simp only [mem_filter, mem_Ico] at hu ⊢
  obtain ⟨⟨hu1, hu2⟩, huq, hui⟩ := hu
  have hlm : L * (q * (m * k0)) ≤ (s + 1) / 2 - J := Nat.div_mul_le_self _ _
  have hu5 : 2 * u < s := by omega
  have hsq : s - u ≡ c [MOD q] := by
    have e1 : s - u + u ≡ 2 * c [MOD q] := by rw [show s - u + u = s by omega]; exact hs1
    have e2 : s - u + u ≡ c + c [MOD q] := by rw [← two_mul]; exact e1
    exact Nat.ModEq.add_right_cancel huq e2
  have hsk : s - u ≡ j [MOD m * k0] := by
    have e1 : s - u + u ≡ i + j [MOD m * k0] := by rw [show s - u + u = s by omega]; exact hs2
    have e2 : s - u + u ≡ j + i [MOD m * k0] := by rw [add_comm j i]; exact e1
    exact Nat.ModEq.add_right_cancel hui e2
  have hum : u % m = i % m := Nat.ModEq.of_mul_right k0 hui
  have hsm : (s - u) % m = j % m := Nat.ModEq.of_mul_right k0 hsk
  exact ⟨⟨⟨hu1, by omega⟩, huq, by rw [hum]; exact hiA⟩, hui,
    ⟨⟨by omega, by omega⟩, hsq, by rw [hsm]; exact hjA⟩, hsk, by omega⟩

/-- Residue sets: if fewer than `m / 2` classes are bad, more than half of the classes are
allowed. -/
theorem exists_allowed (m : ℕ) (Bad : Finset ℕ) (h : 2 * Bad.card < m) :
    ∃ A : Finset ℕ, (∀ a ∈ A, a < m) ∧ m < 2 * A.card ∧
      ∀ a ∈ A, ∀ r ∈ Bad, ¬ a ≡ r [MOD m] := by
  refine ⟨(range m).filter (fun a => a ∉ Bad.image (· % m)), ?_, ?_, ?_⟩
  · intro a ha; exact mem_range.1 (mem_filter.1 ha).1
  · have h1 := card_filter_add_card_filter_not (s := range m) (fun a => a ∉ Bad.image (· % m))
    have h2 : ((range m).filter (fun a => ¬ a ∉ Bad.image (· % m))).card ≤ Bad.card := by
      calc _ ≤ (Bad.image (· % m)).card := by
            apply card_le_card
            intro a ha
            simp only [mem_filter, mem_range, not_not] at ha
            exact ha.2
        _ ≤ Bad.card := card_image_le
    rw [card_range] at h1
    omega
  · intro a ha r hr hmod
    simp only [mem_filter, mem_range] at ha
    apply ha.2
    rw [mem_image]
    refine ⟨r, hr, ?_⟩
    unfold Nat.ModEq at hmod
    rw [← hmod, Nat.mod_eq_of_lt ha.1]

/-- Union of two rich families on two sets, on a common window, with a combined bound. -/
theorem Rich.union_or {V1 V2 : Finset ℕ} {ok1 ok2 : ℕ → ℕ → ℕ → ℕ → Prop} {lo1 hi1 lo hi : ℕ}
    {Ex1 Ex2 : Finset ℕ} {f1 f2 f : ℕ → ℕ → ℕ} (h1 : Rich V1 ok1 lo1 hi1 Ex1 f1)
    (h2 : Rich V2 ok2 lo hi Ex2 f2) (hlo : lo1 ≤ lo) (hhi : hi ≤ hi1)
    (hf1 : ∀ k i j s, ok1 k i j s → f k s ≤ f1 k s)
    (hf2 : ∀ k i j s, ok2 k i j s → f k s ≤ f2 k s) :
    Rich (V1 ∪ V2) (fun k i j s => ok1 k i j s ∨ ok2 k i j s) lo hi (Ex1 ∪ Ex2) f := by
  intro k i hi_ j hj s a b c hok e
  have hc1 : s ∉ Ex1 := fun h => c (mem_union_left _ h)
  have hc2 : s ∉ Ex2 := fun h => c (mem_union_right _ h)
  rcases hok with hok | hok
  · exact (hf1 k i j s hok).trans ((h1 k i hi_ j hj s (hlo.trans a) (b.trans hhi) hc1 hok e).trans
      (PairCnt_mono subset_union_left _ _ _ _))
  · exact (hf2 k i j s hok).trans ((h2 k i hi_ j hj s a b hc2 hok e).trans
      (PairCnt_mono subset_union_right _ _ _ _))

end GrekosTypicalOrder
