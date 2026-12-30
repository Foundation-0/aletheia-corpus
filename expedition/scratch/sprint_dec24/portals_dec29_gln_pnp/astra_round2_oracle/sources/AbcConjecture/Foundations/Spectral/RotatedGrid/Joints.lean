module

public import AbcConjecture.Foundations.Spectral.RotatedGrid.Cells

@[expose] public section

open Finset

namespace AbcFoundations

namespace SpectralArray

namespace Turned

variable {g κ h s : ℕ}

def turn (e : Joint g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def base (e : End κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def cells (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_cells {p : ℤ × ℤ} :
    p ∈ cells κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [cells, mem_Icc, Prod.le_def]

theorem dist_place_cells {p q : ℤ × ℤ} (hp : p ∈ cells κ) (hq : q ∈ cells κ) :
    dist (place p) (place q) ≤ 4 * κ := by
  rw [mem_cells] at hp hq
  have := dist_place_le (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem base_mem (e : End κ) : base e ∈ cells κ := by
  have := e.2.2.2
  simp only [mem_cells, base]
  split_ifs <;> omega

theorem dist_base (i : Fin 2) (j : Fin κ) : dist (place (base (i, true, j))) (place (base (i, false, j))) = κ := by
  refine dist_place_eq ?_ ?_
  · simp [base]
  · simp only [base, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_turn_mem (hs : s < h) (e : Joint (κ * h)) : box h s (turn e) ∈ cells κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [mem_cells]
  refine ⟨⟨le_slot hh ?_, le_slot hh ?_⟩, slot_le hs ?_, slot_le hs ?_⟩ <;> simp only [turn, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem abs_slot_sub_le (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |slot h s t - m| ≤ 1 := by
  have hlow : m ≤ slot h s t := le_slot (by omega) h₁
  have hup : slot h s t ≤ m + 1 := slot_le hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem dist_endJoint_base_le (hs : s < h) (e : End (κ * h)) :
    dist (place (box h s (turn (port e)))) (place (base (coarse e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have hlow : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have hup : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, hturn, hbase⟩ : ∃ a : ℤ,
      turn (port (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      base (coarse (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [turn, port], rfl⟩
  have := dist_place_le (p := box h s (turn (port (i, c, j)))) (q := base (coarse (i, c, j))) (m := 1)
    (abs_slot_sub_le hs ?_ ?_) (abs_slot_sub_le hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [hturn, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end Turned

end SpectralArray

end AbcFoundations
