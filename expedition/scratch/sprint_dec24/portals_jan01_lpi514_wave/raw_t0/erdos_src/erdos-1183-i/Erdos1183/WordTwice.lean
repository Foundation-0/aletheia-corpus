import Erdos1183.WordMoving

/-! A fine reading occurs at most twice on the whole row. The test
length is an independent input and can exceed a logarithmic row cap. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {M : ℕ} {d r t u : ℤ}

structure Band (U : Layout) (i : ℕ) (d : ℤ) : Prop where
  low : (U.D i:ℤ) ≤ d
  high : d < (U.D (i+1):ℤ)

theorem Band.pos (h : U.Band i d) : 0 < d :=
  lt_of_lt_of_le (by exact_mod_cast U.pos i) h.low

theorem Band.dist (h : U.Band i d) (hr : 0 ≤ r) (ht : r < t) (hm : t ≤ M) (x : ℤ) :
    (U.D i:ℤ) ≤ |x+t*d-(x+r*d)| ∧ |x+t*d-(x+r*d)| ≤ (M:ℤ)*U.D (i+1) := by
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_of_pos (mul_pos (by omega) h.pos)]
  exact ⟨h.low.trans (le_mul_of_one_le_left h.pos.le (by omega)),
    mul_le_mul (by omega) h.high.le h.pos.le (by positivity)⟩

theorem Moving.no_three (h : U.Moving H i M) (ha : a ≤ i) (hd : U.Band i d)
    (hr : 0 ≤ r) (ht : r < t) (hu : t < u) (hm : u ≤ M)
    (he : U.plus H a i (x+r*d) = U.plus H a i (x+t*d))
    (hf : U.plus H a i (x+t*d) = U.plus H a i (x+u*d)) : False := by
  obtain ⟨h1,h2⟩ := hd.dist hr ht (hu.le.trans hm) x
  have hv := h.detect ha h1 h2 (plus_V he.symm)
  have hh : i < H := Nat.lt_of_succ_lt h.room
  have ha1 := joint_aux ((key_eq.mp he).fine i ha hh le_rfl)
  have ha2 := joint_aux ((key_eq.mp hf).fine i ha hh le_rfl)
  have hD : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  have hx := Edge.fits_floor (X := x) (Y := d) hD hr ht (hu.le.trans hm)
  exact Regular.no_three (h.valid hv.active) hx hv.rough hv.nonwrap hr ht hu hm ha1 ha2

theorem at_most_two (s : Finset ℕ)
    (h : ∀ r ∈ s, ∀ t ∈ s, ∀ u ∈ s, r < t → t < u → False) : s.card ≤ 2 := by
  rcases s.eq_empty_or_nonempty with hs|hn
  · simp [hs]
  have ha : s ⊆ {s.min' hn,s.max' hn} := by
    intro t ht
    have hm := min'_le s t ht
    have hp := le_max' s t ht
    simp only [mem_insert,mem_singleton]
    by_contra! he
    exact h _ (min'_mem _ hn) t ht _ (max'_mem _ hn) (by omega) (by omega)
  exact (card_le_card ha).trans ((card_insert_le ..).trans (by simp))

theorem Moving.twice {β : Type*} [DecidableEq β] {f : ℤ → β} (h : U.Moving H i M) (ha : a ≤ i)
    (hd : U.Band i d) (hk : ∀ x y, f x = f y → U.plus H a i x = U.plus H a i y)
    (x : ℤ) (v : β) :
    ((range (M+1)).filter fun j : ℕ => f (x+j*d) = v).card ≤ 2 := by
  apply at_most_two
  intro r hr t ht u hu hrt htu
  obtain ⟨_,hr⟩ := mem_filter.mp hr
  obtain ⟨_,ht⟩ := mem_filter.mp ht
  obtain ⟨hg,hu⟩ := mem_filter.mp hu
  have hm := mem_range.mp hg
  exact h.no_three (x := x) (r := r) (t := t) (u := u) ha hd (by omega)
    (by omega) (by omega) (by omega) (hk _ _ (hr.trans ht.symm)) (hk _ _ (ht.trans hu.symm))

end Layout
end
end Erdos1183.Word
