import Erdos1183.Paired
import Mathlib.Data.Int.Interval

/-! Counting points in a thin modular strip without boundary estimates on
the ambient interval beyond a diameter bound. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


theorem fiber_count {X Y : Type*} [DecidableEq Y] {T : Finset X} (f : X → Y) {a b : ℤ}
    (h : ∀ y ∈ T.image f, ((T.filter fun x => f x = y).card : ℤ)*a ≤ b) :
    (T.card : ℤ)*a ≤ ((T.image f).card : ℤ)*b := by
  calc
    _ = ∑ y ∈ T.image f, ((T.filter fun x => f x = y).card : ℤ)*a := by
      rw [← sum_mul,← Nat.cast_sum,← card_eq_sum_card_image f T]
    _ ≤ ∑ _y ∈ T.image f, b := sum_le_sum h
    _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem width_count {T : Finset ℤ} {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∈ T, ∀ y ∈ T, a*(x-y) ≤ b) : (T.card : ℤ)*a ≤ b+a := by
  rcases T.eq_empty_or_nonempty with h0 | ht
  · subst T; simp; omega
  have hh := h _ (max'_mem T ht) _ (min'_mem T ht)
  have hc : T.card ≤ (Icc (T.min' ht) (T.max' ht)).card :=
    card_le_card (fun x hx => mem_Icc.mpr ⟨min'_le _ _ hx,le_max' _ _ hx⟩)
  rw [Int.card_Icc] at hc
  have hw : T.min' ht ≤ T.max' ht := min'_le _ _ (max'_mem T ht)
  have he : (T.card : ℤ) ≤ T.max' ht - T.min' ht + 1 := by omega
  linarith only [hh,mul_le_mul_of_nonneg_right he ha]

variable {T : Finset ℤ} {u c P E N : ℤ}

structure Strip (T : Finset ℤ) (u c P E N : ℤ) (f : ℤ → ℤ) : Prop where
  bound : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N
  fit : ∀ x ∈ T, |u*x + c - P*f x| ≤ E
  error : 0 ≤ E
  limit : 0 ≤ N
  pos : 0 < P

variable {f : ℤ → ℤ}

theorem Strip.pair (h : Strip T u c P E N f) {x y : ℤ} (hx : x ∈ T) (hy : y ∈ T) :
    |u*(x-y) - P*(f x-f y)| ≤ 2*E := by
  have hh := abs_le.mp (h.fit x hx)
  have hi := abs_le.mp (h.fit y hy)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,hi.1,hi.2]


theorem Strip.windows (h : Strip T u c P E N f) :
    ((T.image f).card : ℤ)*P ≤ |u| *N + 2*E + P := by
  have hn := h.limit
  have he := h.error
  refine width_count h.pos.le (by positivity) ?_
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have hh := (abs_le.mp (h.pair hx hy)).1
  have hl : u*(x-y) ≤ |u| *N := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h.bound x hx y hy) (abs_nonneg _)
  linarith only [hh,hl]

theorem Strip.inside (h : Strip T u c P E N f) :
    (T.card : ℤ)*|u| ≤ ((T.image f).card : ℤ)*(2*E+|u|) := by
  have he := h.error
  apply fiber_count f
  intro a _
  refine width_count (abs_nonneg _) (by positivity) ?_
  intro x hx y hy
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  have hh := h.pair hx hy
  rw [ex,ey,sub_self,mul_zero,sub_zero,abs_mul] at hh
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)).trans hh

theorem Strip.count (h : Strip T u c P E N f) :
    (T.card : ℤ)*|u| *P ≤ (|u| *N+2*E+P)*(2*E+|u|) := by
  have he := h.error
  refine (mul_le_mul_of_nonneg_right h.inside h.pos.le).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h.windows (by positivity)

end
end Erdos1183.Row
