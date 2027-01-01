import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Closed walks on the simple cubic lattice

A nearest-neighbour walk of length `m` on `ℤ³` starting at the origin is the same thing as a
word `w : Fin m → Fin 3 × Bool` in the six unit steps `±e_i` (`cubicReturnStep`); it is closed
when its total displacement `∑_j cubicReturnStep (w j)` vanishes.

* `cubicReturn m`: the number `u_m` of closed walks of length `m` from the origin, i.e. the
  constant term of `(∑_i (X_i + X_i⁻¹)) ^ m`.
* `cubicReturnWords σ m d`: for a weight `σ : S → G` on a finite alphabet, the number of words
  of length `m` of total weight `d`; `cubicReturn m = cubicReturnWords cubicReturnStep m 0`.
  It satisfies the transfer recursion `cubicReturnWords_succ`.
* Values and parity: `cubicReturn_zero`, `cubicReturn_two`, `cubicReturn_four`
  (`u_0 = 1`, `u_2 = 6`, `u_4 = 90`) and `cubicReturn_odd` (`u_m = 0` for odd `m`).
* `cubicReturn_sum_abs_le`: a walk of length `m` stays within distance `m` of the origin in
  every coordinate.
-/

namespace Ising3D

/-- The six unit steps of `ℤ³`, labelled by a direction and a sign: `(i, true) ↦ e_i` and
`(i, false) ↦ -e_i`. -/
def cubicReturnStep (s : Fin 3 × Bool) : Site := if s.2 then unitVec s.1 else -unitVec s.1

/-- The number of words `w` of length `m` in a finite alphabet `S` whose total weight
`∑_j σ (w_j)`, for a weight `σ : S → G` with values in a commutative monoid, equals `d`. -/
def cubicReturnWords {S G : Type*} [Fintype S] [AddCommMonoid G] [DecidableEq G]
    (σ : S → G) (m : ℕ) (d : G) : ℕ :=
  (Finset.univ.filter fun w : Fin m → S ↦ ∑ j, σ (w j) = d).card

/-- The number of closed nearest-neighbour walks of length `m` on `ℤ³` from the origin: the
number of words of length `m` in the six unit steps `±e_i` with zero total displacement. -/
def cubicReturn (m : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin m → Fin 3 × Bool ↦ ∑ j, cubicReturnStep (w j) = 0).card

/-- The closed walks are the words in the unit steps of total weight zero. -/
theorem cubicReturn_eq_words (m : ℕ) :
    cubicReturn m = cubicReturnWords cubicReturnStep m 0 := rfl

/-- The empty word has total weight zero. -/
theorem cubicReturnWords_zero {S G : Type*} [Fintype S] [AddCommMonoid G] [DecidableEq G]
    (σ : S → G) (d : G) : cubicReturnWords σ 0 d = if d = 0 then 1 else 0 := by
  rw [cubicReturnWords, Finset.card_filter]
  simp [eq_comm]

/-- **Transfer recursion**: a word of length `m + 1` of total weight `d` is a first letter `s`
followed by a word of length `m` of total weight `d - σ s`. -/
theorem cubicReturnWords_succ {S G : Type*} [Fintype S] [AddCommGroup G] [DecidableEq G]
    (σ : S → G) (m : ℕ) (d : G) :
    cubicReturnWords σ (m + 1) d = ∑ s, cubicReturnWords σ m (d - σ s) := by
  simp only [cubicReturnWords, Finset.card_filter]
  rw [← (Fin.consEquiv fun _ ↦ S).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    eq_sub_iff_add_eq']

/-- There is one closed walk of length `0`. -/
theorem cubicReturn_zero : cubicReturn 0 = 1 := by
  rw [cubicReturn_eq_words, cubicReturnWords_zero]
  simp

/-- There are `6` closed walks of length `2`. -/
theorem cubicReturn_two : cubicReturn 2 = 6 := by
  simp only [cubicReturn_eq_words, cubicReturnWords_succ, cubicReturnWords_zero]
  decide +kernel

/-- There are `90` closed walks of length `4`. -/
theorem cubicReturn_four : cubicReturn 4 = 90 := by
  simp only [cubicReturn_eq_words, cubicReturnWords_succ, cubicReturnWords_zero]
  decide +kernel

/-- The sum of the coordinates of a unit step is odd. -/
theorem cubicReturnStep_sum_emod (s : Fin 3 × Bool) : (∑ i, cubicReturnStep s i) % 2 = 1 := by
  obtain ⟨i, b⟩ := s
  fin_cases i <;> cases b <;>
    simp [cubicReturnStep, unitVec, Pi.single_apply]

/-- The coordinates of a unit step have absolute value at most `1`. -/
theorem cubicReturnStep_abs_le (s : Fin 3 × Bool) (i : Fin 3) : |cubicReturnStep s i| ≤ 1 := by
  obtain ⟨k, b⟩ := s
  cases b <;> by_cases h : i = k <;>
    simp [cubicReturnStep, unitVec, h]

/-- A walk of length `m` stays within distance `m` of the origin in every coordinate. -/
theorem cubicReturn_sum_abs_le {m : ℕ} (w : Fin m → Fin 3 × Bool) (i : Fin 3) :
    |(∑ j, cubicReturnStep (w j)) i| ≤ m := by
  rw [Finset.sum_apply]
  calc |∑ j, cubicReturnStep (w j) i| ≤ ∑ j, |cubicReturnStep (w j) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (1 : ℤ) := Finset.sum_le_sum fun j _ ↦ cubicReturnStep_abs_le _ _
    _ = m := by simp

/-- **Parity**: there is no closed walk of odd length (each step changes the parity of the sum
of the coordinates). -/
theorem cubicReturn_odd {m : ℕ} (hm : Odd m) : cubicReturn m = 0 := by
  rw [cubicReturn, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ hw
  have h1 : (∑ i, (∑ j, cubicReturnStep (w j)) i) % 2 = (m : ℤ) % 2 := by
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm, Finset.sum_int_mod]
    simp only [cubicReturnStep_sum_emod]
    simp
  rw [hw] at h1
  have h2 := Nat.odd_iff.1 hm
  simp only [Pi.zero_apply, Finset.sum_const_zero] at h1
  omega

end Ising3D
