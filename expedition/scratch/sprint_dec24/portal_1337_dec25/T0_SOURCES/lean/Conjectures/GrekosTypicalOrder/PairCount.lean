import Mathlib.Tactic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder

/-!
# Counting pairs in a residue class (richness of a full class)

For coprime moduli `m` and `k`, classes `d` mod `m` and `i` mod `k`, and a sum `s` in the
class `2d` mod `m`, the unordered pairs `u < s - u` with `u ≡ d (m)`, `u ≡ i (k)` and
`J ≤ u` number at least `(s/2 - J) / (m k)`; both members are in class `d` mod `m`, and
`s - u` is in the class `s - i` mod `k`.  This is the counting behind "a full class is
rich" in `results/grekos-typical-order/lower.md`.
-/

namespace GrekosTypicalOrder

open Finset

/-- Among `L * r` consecutive integers, at least `L` are in a given class mod `r`. -/
theorem le_card_Ico_modEq {r : ℕ} (hr : 0 < r) (v J L : ℕ) :
    L ≤ ((Ico J (J + L * r)).filter (fun x => x ≡ v [MOD r])).card := by
  have h1 := Nat.count_modEq_card (b := J + L * r) hr v
  have h2 := Nat.count_modEq_card (b := J) hr v
  have h3 : (J + L * r) / r = J / r + L := by
    rw [Nat.add_mul_div_right _ _ hr]
  have h4 : (J + L * r) % r = J % r := by simp
  have hs : (range (J + L * r)).filter (fun x => x ≡ v [MOD r]) =
      (range J).filter (fun x => x ≡ v [MOD r]) ∪
        (Ico J (J + L * r)).filter (fun x => x ≡ v [MOD r]) := by
    ext x
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    constructor
    · rintro ⟨hx, hv⟩
      by_cases h : x < J
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨⟨not_lt.1 h, hx⟩, hv⟩
    · rintro (⟨hx, hv⟩ | ⟨⟨hx1, hx2⟩, hv⟩)
      · exact ⟨by nlinarith [Nat.zero_le (L * r)], hv⟩
      · exact ⟨hx2, hv⟩
  have hd : Disjoint ((range J).filter (fun x => x ≡ v [MOD r]))
      ((Ico J (J + L * r)).filter (fun x => x ≡ v [MOD r])) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [mem_filter, mem_range, mem_Ico] at hx hx'
    omega
  have hc := congrArg card hs
  rw [card_union_of_disjoint hd, ← Nat.count_eq_card_filter_range,
    ← Nat.count_eq_card_filter_range] at hc
  rw [h4, h3] at h1
  omega

/-- Elements of `[J, J + L m k)` in the class `d` mod `m` and `i` mod `k`
(`m`, `k` coprime): at least `L`. -/
theorem le_card_pairs_class {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hmk : Nat.Coprime m k)
    (d i J L : ℕ) :
    L ≤ ((Ico J (J + L * (m * k))).filter
      (fun x => x ≡ d [MOD m] ∧ x ≡ i [MOD k])).card := by
  obtain ⟨w, hw1, hw2⟩ := Nat.chineseRemainder hmk d i
  have hiff : ∀ x, (x ≡ d [MOD m] ∧ x ≡ i [MOD k]) ↔ x ≡ w [MOD (m * k)] := by
    intro x
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hmk]
    exact ⟨fun ⟨a, b⟩ => ⟨a.trans hw1.symm, b.trans hw2.symm⟩,
      fun ⟨a, b⟩ => ⟨a.trans hw1, b.trans hw2⟩⟩
  have := le_card_Ico_modEq (Nat.mul_pos hm hk) w J L
  simpa [hiff] using this

end GrekosTypicalOrder
