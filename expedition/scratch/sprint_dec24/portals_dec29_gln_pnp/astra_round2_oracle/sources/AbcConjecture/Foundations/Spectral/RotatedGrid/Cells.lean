module

public import AbcConjecture.Foundations.Spectral.ArrayDefs

@[expose] public section

open Finset

namespace AbcFoundations

namespace SpectralArray

namespace Turned

noncomputable def place (p : ℤ × ℤ) : E2 := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem place_injective : Function.Injective place := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : E2 => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : E2 => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem dist_place (p q : ℤ × ℤ) :
    dist (place p) (place q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [place, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem dist_place_le_steps (p q : ℤ × ℤ) :
    dist (place p) (place q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [dist_place, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem dist_place_le {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (place p) (place q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [dist_place, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem dist_place_eq {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (place p) (place q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_place, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def slot (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem slot_mono (hh : 0 < h) {t t' : ℤ} (htt : t ≤ t') : slot h s t ≤ slot h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem le_slot (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ slot h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem slot_le (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : slot h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem sum_slot_step (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |slot h s t - slot h s (t + 2)| = 1 := by
  have hstep (s : ℕ) : |slot h s t - slot h s (t + 2)| = slot h (s + 1) t - slot h s t := by
    have e : slot h s (t + 2) = slot h (s + 1) t := by
      unfold slot
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (slot_mono hh (by omega))), e]
  have hlast : slot h h t = slot h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [slot] using this
  rw [sum_congr rfl fun s _ => hstep s, sum_range_sub fun s => slot h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (slot h s p.1, slot h s p.2)

def Step (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem Step.sum_dist_le (hh : 0 < h) {p q : ℤ × ℤ} (hpq : Step p q) :
    ∑ s ∈ range h, dist (place (box h s p)) (place (box h s q)) ≤ √2 / 2 := by
  have hcut : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using sum_slot_step hh _
  refine (sum_le_sum fun s _ => dist_place_le_steps _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, hcut, Int.cast_one, mul_one]

theorem exists_shift (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, Step (p w) (q w) ∨ Step (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (place (box h s (p w))) (place (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have hmean (w : W) : ∑ s ∈ range h, dist (place (box h s (p w))) (place (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.sum_dist_le hh
    · simpa only [dist_comm] using hw.sum_dist_le hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (place (box h s (p w))) (place (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (place (box h s (p w))) (place (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hmean w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end Turned

end SpectralArray

end AbcFoundations
