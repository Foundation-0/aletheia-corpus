import Conjectures.GrekosTypicalOrder.ExistsP
import Conjectures.GrekosTypicalOrder.Overlap
import Conjectures.GrekosTypicalOrder

/-!
# Auxiliary lemmas for the change of modulus
-/

open Pointwise

namespace GrekosTypicalOrder

open Finset Classical

/-- Nonzero differences between a mark and an element of `P`. -/
def Dset (C P : Finset ℕ) : Finset ℕ :=
  ((C ×ˢ P).filter (fun xe => xe.1 ≠ xe.2)).image
    (fun xe => if xe.2 < xe.1 then xe.1 - xe.2 else xe.2 - xe.1)

theorem card_Dset_le (C P : Finset ℕ) : (Dset C P).card ≤ C.card * P.card := by
  unfold Dset
  calc _ ≤ ((C ×ˢ P).filter (fun xe => xe.1 ≠ xe.2)).card := card_image_le
    _ ≤ (C ×ˢ P).card := card_filter_le _ _
    _ = _ := card_product _ _

theorem zero_notMem_Dset (C P : Finset ℕ) : 0 ∉ Dset C P := by
  unfold Dset
  intro h
  obtain ⟨⟨x, e⟩, hxe, h0⟩ := mem_image.1 h
  simp only [mem_filter] at hxe
  have := hxe.2
  simp only at this h0
  split_ifs at h0 <;> omega

theorem mem_Dset {C P : Finset ℕ} {x e n : ℕ} (hx : x ∈ C) (he : e ∈ P) (hne : e ≠ x)
    (hn : (n : ℤ) = (x : ℤ) - e ∨ (n : ℤ) = (e : ℤ) - x) (hn0 : 0 < n) : n ∈ Dset C P := by
  unfold Dset
  refine mem_image.2 ⟨(x, e), mem_filter.2 ⟨mem_product.2 ⟨hx, he⟩, fun h => hne h.symm⟩, ?_⟩
  simp only
  split_ifs with h <;> omega

/-- Independence for differences yields the edge-avoidance hypotheses of `uniqueAt_union`. -/
theorem edges_of_indep {C P I : Finset ℕ} (hI : ∀ u ∈ I, ∀ v ∈ I, v - u ∉ Dset C P)
    {x : ℕ} (hx : x ∈ C) {t w e : ℕ} (ht : t ∈ I) (hw : w ∈ I) (he : e ∈ P) (hne : e ≠ x) :
    (t : ℤ) - w ≠ (x : ℤ) - e ∧ (w : ℤ) - t ≠ (x : ℤ) - e := by
  constructor
  · intro h
    by_cases hlt : w < t
    · exact hI w hw t ht (mem_Dset hx he hne (Or.inl (by omega)) (by omega))
    · have : t = w ∨ t < w := by omega
      rcases this with rfl | h2
      · omega
      · exact hI t ht w hw (mem_Dset hx he hne (Or.inr (by omega)) (by omega))
  · intro h
    by_cases hlt : t < w
    · exact hI t ht w hw (mem_Dset hx he hne (Or.inl (by omega)) (by omega))
    · have : t = w ∨ w < t := by omega
      rcases this with rfl | h2
      · omega
      · exact hI w hw t ht (mem_Dset hx he hne (Or.inr (by omega)) (by omega))

/-- Terms of a three-term representation are at most the sum. -/
theorem three_of_small {S S' : Set ℕ} {g : ℕ} (h : g ∈ 3 • S)
    (hS : ∀ x ∈ S, x ≤ g → x ∈ S') : g ∈ 3 • S' := by
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_three.1 h
  exact mem_three.2 ⟨x, hS x hx (by omega), y, hS y hy (by omega), z, hS z hz (by omega), rfl⟩

theorem Gf_pos (Δ s : ℕ) : 0 < Gf Δ s := by unfold Gf; positivity

theorem sub_class {q e g r : ℕ} (hq : 0 < q) (heg : e ≤ g)
    (he : e ≡ g + (q - 1) * r [MOD q]) : g - e ≡ r [MOD q] := by
  have h1 : e + r ≡ g + (q - 1) * r + r [MOD q] := he.add_right _
  have h2 : g + (q - 1) * r + r ≡ g [MOD q] := by
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have : g + (q' + 1 - 1) * r + r = g + (q' + 1) * r := by
      simp only [Nat.add_sub_cancel]; ring
    rw [this]
    simp [Nat.ModEq, Nat.add_mul_mod_self_left]
  have h3 : e + r ≡ g [MOD q] := h1.trans h2
  have h4 : (g - e) + e ≡ r + e [MOD q] := by
    rw [show g - e + e = g by omega, add_comm r e]; exact h3.symm
  exact Nat.ModEq.add_right_cancel' e h4

end GrekosTypicalOrder
