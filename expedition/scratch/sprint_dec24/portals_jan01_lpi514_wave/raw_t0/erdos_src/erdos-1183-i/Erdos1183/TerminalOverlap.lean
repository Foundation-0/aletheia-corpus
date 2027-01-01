import Erdos1183.TerminalCount
import Mathlib.Data.Finset.Max

/-! Two rows with distinct positive steps share at most half the
longer row, rounded up. A family avoiding such a pair has a single
step, and its two extreme rows cover the entire range. -/

namespace Erdos1183.Terminal

open Finset

/-- N is the number of gaps, so a positive-step row has N+1 sites. -/
def row (b e N : ℕ) : Finset ℕ := (range (N + 1)).image fun j => b + j * e

variable {a b d e n m x y : ℕ}

@[simp] theorem mem_row : x ∈ row b e n ↔ ∃ j ≤ n, b + j * e = x := by
  simp [row, Nat.lt_succ_iff]

theorem row_card (he : 0 < e) : (row b e n).card = n + 1 := by
  rw [row, card_image_of_injective,card_range]
  exact fun i j h => Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel h)

theorem row_first : b ∈ row b e n :=
  mem_row.mpr ⟨0, Nat.zero_le _, by simp⟩

theorem row_last : b + n * e ∈ row b e n :=
  mem_row.mpr ⟨n, Nat.le_refl _,rfl⟩

theorem row_gap (hx : x ∈ row a d m) (hy : y ∈ row a d m) (hlt : x < y) :
    x + d ≤ y := by
  obtain ⟨i,-,rfl⟩ := mem_row.mp hx
  obtain ⟨j,-,rfl⟩ := mem_row.mp hy
  have hij := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_add_lt_add_left hlt)
  have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hij)
  rw [Nat.succ_mul] at this
  omega

theorem row_overlap_lt (hed : e < d) :
    2 * (row b e n ∩ row a d m).card ≤ n + 2 := by
  let S := row b e n ∩ row a d m
  have hf : ∀ z ∈ S, ∃ j ≤ n, b + j * e = z :=
    fun _ hz => mem_row.mp (mem_inter.mp hz).1
  choose! f hfr hfe using hf
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → f x / 2 < f y / 2 := by
    intro x hx y hy hxy
    have hgap := row_gap (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy
    have hx' := hfe x hx
    have hy' := hfe y hy
    by_contra hn
    have hle : f y ≤ f x + 1 := by omega
    have hm := Nat.mul_le_mul_right e hle
    rw [Nat.succ_mul] at hm
    omega
  have hcard : S.card ≤ (range (n/2+1)).card := by
    refine card_le_card_of_injOn (fun z => f z / 2) ?_ ?_
    · intro z hz
      have := hfr z hz
      exact mem_range.mpr (show f z / 2 < n / 2 + 1 by omega)
    · intro x hx y hy heq
      rcases lt_trichotomy x y with h | h | h
      · exact absurd heq (ne_of_lt (hsep x hx y hy h))
      · exact h
      · exact absurd heq (ne_of_gt (hsep y hy x hx h))
  rw [card_range] at hcard
  change 2 * S.card ≤ n + 2
  omega

theorem common_step (h : max n m + 2 < 2 * (row b e n ∩ row a d m).card) : e = d := by
  rcases lt_trichotomy e d with he | he | he
  · have := row_overlap_lt (a := a) (b := b) (n := n) (m := m) he
    omega
  · exact he
  · rw [inter_comm] at h
    have := row_overlap_lt (a := b) (b := a) (n := m) (m := n) he
    omega


theorem row_align (he : 0 < e) (hle : a ≤ b)
    (hn : (row a e n ∩ row b e m).Nonempty) :
    ∃ j ≤ n, b = a + j * e := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨i,ih,ix⟩ := mem_row.mp (mem_inter.mp hx).1
  obtain ⟨j,-,jx⟩ := mem_row.mp (mem_inter.mp hx).2
  have hji : j ≤ i := Nat.le_of_mul_le_mul_right (by omega : j * e ≤ i * e) he
  refine ⟨i - j,by omega,?_⟩
  have hm : i * e = (i - j) * e + j * e := by rw [← Nat.add_mul, Nat.sub_add_cancel hji]
  omega

theorem row_union {j : ℕ} (hj : j ≤ n) (hb : b = a + j * e) :
    row a e (j + m) ⊆ row a e n ∪ row b e m := by
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hz
  by_cases h : i ≤ n
  · exact mem_union.mpr (Or.inl (mem_row.mpr ⟨i,h,rfl⟩))
  · refine mem_union.mpr (Or.inr (mem_row.mpr ⟨i-j, by omega,?_⟩))
    rw [hb, Nat.add_assoc, ← Nat.add_mul,Nat.add_sub_of_le (by omega : j ≤ i)]

theorem row_sub {l : ℕ} (hl : l ≤ n) : row b e l ⊆ row b e n := by
  intro x hx
  obtain ⟨i,hi,ix⟩ := mem_row.mp hx
  exact mem_row.mpr ⟨i,hi.trans hl,ix⟩

end Erdos1183.Terminal
