import Conjectures.GrekosTypicalOrder.RichInf
import Conjectures.GrekosTypicalOrder.Cover

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem coverage_of_richK {E I : Finset ℕ} {m d M k : ℕ} {lo hi : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : Rich I ok lo hi Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, lo ≤ s → s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E, e ≤ M) (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, lo ≤ s → ∃ a ∈ E, ∃ b ∈ E, s = a + b)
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
  · obtain ⟨a, ha, b, hb, hab⟩ := hExs _ hex (by omega)
    exact mem_three.2 ⟨e, Or.inl he, a, Or.inl ha, b, Or.inl hb, by omega⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_pair_of_rich h hk (hspec _ (by omega) hs) (by omega) (by omega) hex
      (hf _ (by omega) (by omega))
    exact mem_three.2 ⟨e, Or.inl he, u, Or.inr hu, v, Or.inr hv, by omega⟩


/-- Coverage by a finite part and an infinite rich set. -/
theorem coverage_of_richIK {E : Finset ℕ} {I : Set ℕ} {m d M k lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : RichI I ok lo Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, lo ≤ s → s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E, e ≤ M) (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, lo ≤ s → ∃ a ∈ E, ∃ b ∈ E, s = a + b)
    (hf : ∀ s, lo ≤ s → 1 ≤ f k s) {g : ℕ} (hg : lo + M ≤ g) :
    g ∈ 3 • ((E : Set ℕ) ∪ I) := by
  have := coverage_of_richK (rich_tr_of_richI h g) hm hk hspec hEM hEcl hExs
    (fun s h1 _ => hf s h1) hg le_rfl
  obtain ⟨x, hx, y, hy, z, hz, hs⟩ := mem_three.1 this
  refine mem_three.2 ⟨x, ?_, y, ?_, z, ?_, hs⟩
  · exact hx.imp id (fun h => (mem_tr.1 h).2)
  · exact hy.imp id (fun h => (mem_tr.1 h).2)
  · exact hz.imp id (fun h => (mem_tr.1 h).2)


/-- Coverage with separate "picker" set `E0 ⊆ F`: the exceptional sums are sums of two elements
of the larger finite set `F`. -/
theorem coverage_genK {F E0 : Finset ℕ} {I : Set ℕ} {m d M k lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : RichI I ok lo Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, lo ≤ s → s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E0, e ≤ M) (hEF : E0 ⊆ F) (hEcl : ∀ r, ∃ e ∈ E0, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, lo ≤ s → ∃ a ∈ F, ∃ b ∈ F, s = a + b)
    (hf : ∀ s, lo ≤ s → 1 ≤ f k s) {g : ℕ} (hg : lo + M ≤ g) :
    g ∈ 3 • ((F : Set ℕ) ∪ I) := by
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
  · obtain ⟨a, ha, b, hb, hab⟩ := hExs _ hex (by omega)
    exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hEF he)), a, Or.inl (Finset.mem_coe.2 ha), b,
      Or.inl (Finset.mem_coe.2 hb), by omega⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_pair_of_rich (rich_tr_of_richI h g) hk (hspec _ (by omega) hs)
      (by omega) (by omega) hex (hf _ (by omega))
    exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hEF he)), u,
      Or.inr (mem_tr.1 hu).2, v, Or.inr (mem_tr.1 hv).2, by omega⟩

end GrekosTypicalOrder
