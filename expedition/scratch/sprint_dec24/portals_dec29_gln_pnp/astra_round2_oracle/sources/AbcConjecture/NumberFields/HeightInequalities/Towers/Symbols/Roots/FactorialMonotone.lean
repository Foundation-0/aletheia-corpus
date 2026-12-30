module
public import AbcConjecture.NumberFields.HeightInequalities.Towers.Symbols.Roots
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Towers.Symbols

namespace FactorialMono

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem value_factorial_pos (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem value_factorial_antitone (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (hmd : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial hmd
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem one_le_value_nat (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem one_le_value_factorial (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (one_le_value_nat w h k.succ_pos) ih

end FactorialMono

open FactorialMono in
theorem factorialMono : FactorialMono := by
  intro L _ _ w m d hmd
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (value_factorial_pos w d) (value_factorial_antitone w h hmd))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (one_le_value_factorial w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (one_le_value_factorial w h d))]

end AbcNumberFields.Extra.Towers.Symbols
