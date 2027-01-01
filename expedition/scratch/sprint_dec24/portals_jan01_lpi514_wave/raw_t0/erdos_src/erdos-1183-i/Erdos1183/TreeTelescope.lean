import Erdos1183.TreeTrace
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A delay of B levels before a forced extra incomparable item costs only
4B in total reciprocal trace mass. This uses a uniform clean-tile index. -/

namespace Erdos1183.Tree

open Finset
open scoped BigOperators

theorem delay_sum (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1) (n B : ℕ) :
    ∑ i ∈ range n, (a i - a (i+B)) ≤ (B : ℝ) := by
  have h := sum_range_add a B n
  rw [add_comm B n, sum_range_add a n B] at h
  have h0 : 0 ≤ ∑ i ∈ range B, a (n+i) := sum_nonneg fun _ _ => ha _
  have h1 : ∑ i ∈ range B, a i ≤ (B : ℝ) := calc
    _ ≤ ∑ _i ∈ range B, (1 : ℝ) := sum_le_sum fun i _ => hb i
    _ = _ := by simp
  rw [sum_sub_distrib]
  simp_rw [add_comm B] at h
  linarith

theorem delay_fee (a e : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, a i ≤ 1)
    (hm : Antitone a) (n B : ℕ)
    (he : ∀ i < n, e i ≤ 2 * a i)
    (hx : ∀ i < n, 0 < e i → 2 * a (i+B) ≤ a i) :
    ∑ i ∈ range n, e i ≤ 4 * B := calc
  _ ≤ ∑ i ∈ range n, 4 * (a i - a (i+B)) := by
    apply sum_le_sum
    intro i hi
    rcases le_or_gt (e i) 0 with h | h
    · have := hm (Nat.le_add_right i B)
      linarith
    · linarith [he i (mem_range.mp hi), hx i (mem_range.mp hi) h]
  _ ≤ _ := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (delay_sum a ha hb n B) (by norm_num)

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {A B : Finset α}

noncomputable def mass (A : Finset α) : ℝ := 1 / ((traces A).card : ℝ)

theorem trace_pos (A : Finset α) : 0 < ((traces A).card : ℝ) := by
  exact Nat.cast_pos.mpr (card_pos.mpr (trace_nonempty A))

theorem mass_pos (A : Finset α) : 0 < mass A := one_div_pos.mpr (trace_pos A)

theorem mass_le_one (A : Finset α) : mass A ≤ 1 := by
  apply (div_le_iff₀ (trace_pos A)).mpr
  rw [one_mul]
  exact Nat.one_le_cast.mpr (card_pos.mpr (trace_nonempty A))

theorem mass_anti (h : A ⊆ B) : mass B ≤ mass A :=
  one_div_le_one_div_of_le (trace_pos A) (Nat.cast_le.mpr (trace_card_mono h))

theorem mass_half (h : A ⊆ B) {x : α} (hx : x ∈ B) (ha : Apart A {x}) :
    2 * mass B ≤ mass A := by
  unfold mass
  rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (trace_pos B) (trace_pos A), one_mul]
  exact_mod_cast trace_double h hx ha


/-- Any extra cobounding interval forces a new independent active component
at most B levels farther down, unless the scale list has already ended.
The constant 2 in the charge hypothesis permits both neighbours. -/
theorem extra_fee (S : ℕ → Finset α) (hs : Monotone S) (e : ℕ → ℝ) (n B : ℕ)
    (he : ∀ i < n, e i ≤ 2 * mass (S i))
    (hx : ∀ i < n, 0 < e i → i+B < n →
      ∃ x ∈ S (i+B), Apart (S i) {x}) :
    ∑ i ∈ range n, e i ≤ 4 * B := by
  let a i := if i < n then mass (S i) else (0 : ℝ)
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    dsimp [a]
    split
    · exact (mass_pos _).le
    · exact le_rfl
  have hb : ∀ i, a i ≤ 1 := by
    intro i
    dsimp [a]
    split
    · exact mass_le_one _
    · exact zero_le_one
  have hm : Antitone a := by
    intro i j hij
    by_cases hj : j < n
    · simp only [a,hj,hij.trans_lt hj,↓reduceIte]
      exact mass_anti (hs hij)
    · simpa only [a,hj,↓reduceIte] using ha i
  refine delay_fee a e ha hb hm n B ?_ ?_
  · intro i hi
    simpa only [a,hi,↓reduceIte] using he i hi
  · intro i hi he'
    by_cases hh : i+B < n
    · obtain ⟨x,hx',haper⟩ := hx i hi he' hh
      simpa only [a,hi,hh,↓reduceIte] using
        mass_half (hs (Nat.le_add_right i B)) hx' haper
    · simpa only [a,hh,↓reduceIte,mul_zero] using ha i


/-- An origin-by-origin bound. All through-time contributions together
cost at most one per selected index. The nonnegative extra fee array e
represents the sum over indices, level by level. -/
theorem fixed_origin {ι : Type*} (r : Finset ι) (c : ι → ℝ)
    (S : ℕ → Finset α) (hs : Monotone S) (e : ℕ → ℝ) (n B : ℕ)
    (he : ∀ i < n, e i ≤ 2 * mass (S i))
    (hx : ∀ i < n, 0 < e i → i+B < n →
      ∃ x ∈ S (i+B), Apart (S i) {x})
    (hc : ∑ j ∈ r, c j ≤ (r.card : ℝ) + ∑ i ∈ range n, e i) :
    (𝔼 j ∈ r, c j) ≤ 1 + 4 * B / (r.card : ℝ) := by
  rw [expect_eq_sum_div_card]
  refine le_trans (div_le_div_of_nonneg_right
    (hc.trans (add_le_add_right (extra_fee S hs e n B he hx) _)) (Nat.cast_nonneg r.card)) ?_
  rw [add_div]
  exact add_le_add_left (div_self_le_one _) _

/-- Average a bound allowing an arbitrary nonnegative error on exceptional origins. -/
theorem average_origin {ι Ω : Type*} {r : Finset ι} {o : Finset Ω}
    (ho : o.Nonempty) (c : Ω → ι → ℝ) (err : Ω → ℝ) {limit δ : ℝ}
    (hgood : ∀ u ∈ o, (𝔼 j ∈ r, c u j) ≤ limit + err u)
    (hbad : (𝔼 u ∈ o, err u) ≤ δ) :
    (𝔼 u ∈ o, 𝔼 j ∈ r, c u j) ≤ limit + δ := by
  have hf := expect_le_expect hgood
  rw [expect_add_distrib, expect_const ho] at hf
  exact hf.trans (add_le_add_right hbad _)

end Erdos1183.Tree
