import Conjectures.GrekosTypicalOrder.ThinRich
import Conjectures.GrekosTypicalOrder

/-!
# Coverage by a finite part and a rich window

A rich window `I` (for a positive modulus `k` and an admissible sum) contains two elements
with sum `s` whenever `f s ≥ 1`.  If a finite set `E` meets every class modulo `m`, then every
`g ∈ [lo + M, hi]` is a sum of three terms of `E ∪ I`, unless `g - e` lies in the exceptional list
`Ex` (sums of two elements of `E`), in which case `g ∈ 3E`.
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem exists_pair_of_rich {I : Finset ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo hi : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (h : Rich I ok lo hi Ex f) {k s : ℕ} (_hk : 0 < k) (hspec : ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hs1 : lo ≤ s) (hs2 : s ≤ hi) (hs3 : s ∉ Ex) (hf : 1 ≤ f k s) :
    ∃ u ∈ I, ∃ v ∈ I, u + v = s := by
  obtain ⟨i, hi, j, hj, hok, hsij⟩ := hspec
  have h1 := h k i hi j hj s hs1 hs2 hs3 hok hsij
  have hpos : 0 < PairCnt I k i j s := lt_of_lt_of_le hf h1
  obtain ⟨u, hu⟩ := Finset.card_pos.1 hpos
  simp only [mem_filter] at hu
  exact ⟨u, hu.1, s - u, hu.2.2.1, by omega⟩

theorem coverage_of_rich {E I : Finset ℕ} {m d M k : ℕ} {lo hi : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : Rich I ok lo hi Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E, e ≤ M) (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, ∃ a ∈ E, ∃ b ∈ E, s = a + b)
    (hf : ∀ s, lo ≤ s → s ≤ hi → 1 ≤ f k s) {g : ℕ} (hg1 : lo + M ≤ g) (hg2 : g ≤ hi) :
    g ∈ 3 • ((E : Set ℕ) ∪ (I : Set ℕ)) := by
  obtain ⟨e, he, hecl⟩ := hEcl (g + (m - 1) * (2 * d))
  have heM := hEM e he
  have hs : g - e ≡ 2 * d [MOD m] := by
    have h1 : e + 2 * d ≡ g + (m - 1) * (2 * d) + 2 * d [MOD m] := hecl.add_right _
    have h2 : g + (m - 1) * (2 * d) + 2 * d ≡ g [MOD m] := by
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have : g + (m' + 1 - 1) * (2 * d) + 2 * d = g + (m' + 1) * (2 * d) := by
        simp only [Nat.add_sub_cancel]; ring
      rw [this]
      simp [Nat.ModEq, Nat.add_mul_mod_self_left]
    have h3 : e + 2 * d ≡ g [MOD m] := h1.trans h2
    have h4 : (g - e) + e ≡ 2 * d + e [MOD m] := by
      rw [show g - e + e = g by omega, add_comm (2 * d) e]; exact h3.symm
    exact Nat.ModEq.add_right_cancel' e h4
  by_cases hex : g - e ∈ Ex
  · obtain ⟨a, ha, b, hb, hab⟩ := hExs _ hex
    exact mem_three.2 ⟨e, Or.inl he, a, Or.inl ha, b, Or.inl hb, by omega⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_pair_of_rich h hk (hspec _ hs) (by omega) (by omega) hex
      (hf _ (by omega) (by omega))
    exact mem_three.2 ⟨e, Or.inl he, u, Or.inr hu, v, Or.inr hv, by omega⟩

end GrekosTypicalOrder
