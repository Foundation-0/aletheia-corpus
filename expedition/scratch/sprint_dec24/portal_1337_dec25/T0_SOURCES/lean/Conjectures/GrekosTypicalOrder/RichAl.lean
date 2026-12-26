import Conjectures.GrekosTypicalOrder.TagBridge

/-!
# Richness restricted to allowed classes modulo `p`

`okR Ks p Al m d` is `okC Ks m d` with the extra requirement that, for `k = p`, both
residues lie in the allowed set `Al` (classes modulo `p` avoided by the tail are excluded).
-/

namespace GrekosTypicalOrder

open Finset Classical

def okR (Ks : Finset ℕ) (p : ℕ) (Al : Finset ℕ) (m d : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop :=
  fun k i j s => okC Ks m d k i j s ∧ (k = p → i ∈ Al ∧ j ∈ Al)

theorem okR_okC {Ks p Al m d k i j s} (h : okR Ks p Al m d k i j s) : okC Ks m d k i j s := h.1

theorem PairCntS_one_ge {V : Set ℕ} {k i j s : ℕ} :
    PairCntS V k i j s ≤ PairCntS V 1 0 0 s := by
  unfold PairCntS PairCnt
  refine card_le_card ?_
  intro u hu
  simp only [mem_filter] at hu ⊢
  obtain ⟨hu0, _, hu2, _, hu4⟩ := hu
  exact ⟨hu0, Nat.modEq_one, hu2, Nat.modEq_one, hu4⟩

/-- Tagged richness (tag modulus `p`, `Ks = {1}`) gives allowed-class richness for `{1, p}`. -/
theorem richI_okR_of_tag {T : Set ℕ} {p q c lo : ℕ} {Al Ex : Finset ℕ} {f : ℕ → ℕ → ℕ}
    (hp : 1 < p) (hAl : ∀ a ∈ Al, a < p) (hAc : p < 2 * Al.card)
    (hT : RichI T (okTag {1} p Al q c) lo Ex f) :
    RichI T (okR {1, p} p Al q c) lo Ex (fun _ s => f p s) := by
  intro k i hi j hj s h1 h3 hok h5
  obtain ⟨⟨hk, hs⟩, hij⟩ := hok
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := exists_add_mod_of_card_gt_half (by omega) Al hAl hAc s
    have := hT p a (hAl a ha) b (hAl b hb) s h1 h3
      ⟨⟨1, by simp, by simp⟩, by rw [Nat.mod_eq_of_lt (hAl a ha)]; exact ha,
        by rw [Nat.mod_eq_of_lt (hAl b hb)]; exact hb, hs⟩ hab.symm
    exact this.trans PairCntS_one_ge
  · obtain ⟨hi', hj'⟩ := hij rfl
    exact hT k i hi j hj s h1 h3
      ⟨⟨1, by simp, by simp⟩, by rw [Nat.mod_eq_of_lt hi]; exact hi',
        by rw [Nat.mod_eq_of_lt hj]; exact hj', hs⟩ h5

end GrekosTypicalOrder
