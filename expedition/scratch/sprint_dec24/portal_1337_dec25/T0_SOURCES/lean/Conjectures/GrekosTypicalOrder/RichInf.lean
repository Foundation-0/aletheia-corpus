import Conjectures.GrekosTypicalOrder.ThinRichInf
import Conjectures.GrekosTypicalOrder.RichTag
import Conjectures.GrekosTypicalOrder.Cover

/-!
# Infinite versions of the richness lemmas
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

theorem richI_of_tr {V : Set ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop} {lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} (h : ∀ H, Rich (tr V H) ok lo H Ex f) : RichI V ok lo Ex f :=
  fun k i hi j hj s h1 h3 h4 h5 => h s k i hi j hj s h1 le_rfl h3 h4 h5

theorem tr_mono {V V' : Set ℕ} (h : V ⊆ V') (H : ℕ) : tr V H ⊆ tr V' H := by
  intro x hx
  rw [mem_tr] at hx ⊢
  exact ⟨hx.1, h hx.2⟩

theorem RichI.mono {V V' : Set ℕ} {ok ok' : ℕ → ℕ → ℕ → ℕ → Prop} {lo lo' : ℕ}
    {Ex Ex' : Finset ℕ} {f g : ℕ → ℕ → ℕ} (h : RichI V ok lo Ex f)
    (hV : V ⊆ V') (hok : ∀ k i j s, ok' k i j s → ok k i j s) (hlo : lo ≤ lo')
    (hEx : Ex ⊆ Ex') (hfg : ∀ k s, g k s ≤ f k s) : RichI V' ok' lo' Ex' g := by
  intro k i hi j hj s h1 h3 h4 h5
  exact (hfg k s).trans ((h k i hi j hj s (hlo.trans h1) (fun hs => h3 (hEx hs))
    (hok k i j s h4) h5).trans (PairCnt_mono (tr_mono hV s) _ _ _ _))

theorem RichI.union_or {V1 V2 : Set ℕ} {ok1 ok2 : ℕ → ℕ → ℕ → ℕ → Prop} {lo1 lo : ℕ}
    {Ex1 Ex2 : Finset ℕ} {f1 f2 f : ℕ → ℕ → ℕ} (h1 : RichI V1 ok1 lo1 Ex1 f1)
    (h2 : RichI V2 ok2 lo Ex2 f2) (hlo : lo1 ≤ lo)
    (hf1 : ∀ k i j s, ok1 k i j s → f k s ≤ f1 k s)
    (hf2 : ∀ k i j s, ok2 k i j s → f k s ≤ f2 k s) :
    RichI (V1 ∪ V2) (fun k i j s => ok1 k i j s ∨ ok2 k i j s) lo (Ex1 ∪ Ex2) f := by
  intro k i hi j hj s a c hok e
  have hc1 : s ∉ Ex1 := fun h => c (mem_union_left _ h)
  have hc2 : s ∉ Ex2 := fun h => c (mem_union_right _ h)
  rcases hok with hok | hok
  · exact (hf1 k i j s hok).trans ((h1 k i hi j hj s (hlo.trans a) hc1 hok e).trans
      (PairCnt_mono (tr_mono Set.subset_union_left s) _ _ _ _))
  · exact (hf2 k i j s hok).trans ((h2 k i hi j hj s a hc2 hok e).trans
      (PairCnt_mono (tr_mono Set.subset_union_right s) _ _ _ _))

theorem tr_window (m d J H : ℕ) :
    tr {x | J ≤ x ∧ x ≡ d [MOD m]} H = (Ico J (H + 1)).filter (fun x => x ≡ d [MOD m]) := by
  ext x
  rw [mem_tr]
  simp only [Set.mem_ofPred_eq, mem_filter, mem_Ico]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨b, by omega⟩, c⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by omega, a, c⟩

/-- The full class window above `J` is rich (infinite form of `rich_window`). -/
theorem rich_window_inf {m : ℕ} (hm : 0 < m) (d J : ℕ) (Ks : Finset ℕ) (B : ℕ)
    (hKs : ∀ k ∈ Ks, 0 < k ∧ Nat.Coprime m k ∧ m * k ≤ B) :
    RichI {x | J ≤ x ∧ x ≡ d [MOD m]} (okC Ks m d) (2 * J) ∅
      (fun _ s => ((s + 1) / 2 - J) / B) := by
  apply richI_of_tr
  intro H
  rw [tr_window]
  exact (rich_window hm d J H Ks B hKs).mono (V' := _) subset_rfl (fun _ _ _ _ h => h) le_rfl
    (by omega) subset_rfl (fun _ _ => le_rfl)

/-- Tagged window (infinite form of `rich_window_tag`). -/
theorem rich_window_tag_inf {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (A : Finset ℕ) (c J : ℕ)
    (Ks : Finset ℕ) (B : ℕ)
    (hKs : ∀ k0 ∈ Ks, 0 < k0 ∧ Nat.Coprime q (m * k0) ∧ q * (m * k0) ≤ B) :
    RichI {x | J ≤ x ∧ x ≡ c [MOD q] ∧ x % m ∈ A} (okTag Ks m A q c) (2 * J) ∅
      (fun _ s => ((s + 1) / 2 - J) / B) := by
  apply richI_of_tr
  intro H
  have : tr {x | J ≤ x ∧ x ≡ c [MOD q] ∧ x % m ∈ A} H =
      (Ico J (H + 1)).filter (fun x => x ≡ c [MOD q] ∧ x % m ∈ A) := by
    ext x
    rw [mem_tr]
    simp only [Set.mem_ofPred_eq, mem_filter, mem_Ico]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨b, by omega⟩, c, d⟩
    · rintro ⟨⟨a, b⟩, c, d⟩; exact ⟨by omega, a, c, d⟩
  rw [this]
  exact (rich_window_tag hm hq A c J H Ks B hKs).mono (V' := _) subset_rfl
    (fun _ _ _ _ h => h) le_rfl (by omega) subset_rfl (fun _ _ => le_rfl)

/-- Coverage by a finite part and an infinite rich set. -/
theorem coverage_of_richI {E : Finset ℕ} {I : Set ℕ} {m d M k lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : RichI I ok lo Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E, e ≤ M) (hEcl : ∀ r, ∃ e ∈ E, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, ∃ a ∈ E, ∃ b ∈ E, s = a + b)
    (hf : ∀ s, lo ≤ s → 1 ≤ f k s) {g : ℕ} (hg : lo + M ≤ g) :
    g ∈ 3 • ((E : Set ℕ) ∪ I) := by
  have := coverage_of_rich (rich_tr_of_richI h g) hm hk hspec hEM hEcl hExs
    (fun s h1 _ => hf s h1) hg le_rfl
  obtain ⟨x, hx, y, hy, z, hz, hs⟩ := mem_three.1 this
  refine mem_three.2 ⟨x, ?_, y, ?_, z, ?_, hs⟩
  · exact hx.imp id (fun h => (mem_tr.1 h).2)
  · exact hy.imp id (fun h => (mem_tr.1 h).2)
  · exact hz.imp id (fun h => (mem_tr.1 h).2)

/-- Coverage with separate "picker" set `E0 ⊆ F`: the exceptional sums are sums of two elements
of the larger finite set `F`. -/
theorem coverage_gen {F E0 : Finset ℕ} {I : Set ℕ} {m d M k lo : ℕ} {Ex : Finset ℕ}
    {f : ℕ → ℕ → ℕ} {ok : ℕ → ℕ → ℕ → ℕ → Prop}
    (h : RichI I ok lo Ex f) (hm : 0 < m) (hk : 0 < k)
    (hspec : ∀ s, s ≡ 2 * d [MOD m] → ∃ i < k, ∃ j < k, ok k i j s ∧ s ≡ i + j [MOD k])
    (hEM : ∀ e ∈ E0, e ≤ M) (hEF : E0 ⊆ F) (hEcl : ∀ r, ∃ e ∈ E0, e ≡ r [MOD m])
    (hExs : ∀ s ∈ Ex, ∃ a ∈ F, ∃ b ∈ F, s = a + b)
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
  · obtain ⟨a, ha, b, hb, hab⟩ := hExs _ hex
    exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hEF he)), a, Or.inl (Finset.mem_coe.2 ha), b,
      Or.inl (Finset.mem_coe.2 hb), by omega⟩
  · obtain ⟨u, hu, v, hv, huv⟩ := exists_pair_of_rich (rich_tr_of_richI h g) hk (hspec _ hs)
      (by omega) (by omega) hex (hf _ (by omega))
    exact mem_three.2 ⟨e, Or.inl (Finset.mem_coe.2 (hEF he)), u,
      Or.inr (mem_tr.1 hu).2, v, Or.inr (mem_tr.1 hv).2, by omega⟩

end GrekosTypicalOrder
