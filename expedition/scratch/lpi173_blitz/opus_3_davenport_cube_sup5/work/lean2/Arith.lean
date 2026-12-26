namespace ArithTest

theorem dio_coord_bounds {m P X : Int} (hm : 2 ≤ m) (hX : X = m * P) :
    (P = 0 ∧ X = 0) ∨ (1 ≤ P ∧ m + 2 * P - 2 ≤ X) ∨ (P ≤ -1 ∧ X ≤ -m + 2 * P + 2) := by
  rcases Int.lt_trichotomy P 0 with h | h | h
  · right; right
    have : 0 ≤ (m - 2) * (-P - 1) := Int.mul_nonneg (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    have e : (m - 2) * (-P - 1) = -(m * P) - m + 2 * P + 2 := by grind
    omega
  · left; subst h; simp at hX; exact ⟨rfl, hX⟩
  · right; left
    have : 0 ≤ (m - 2) * (P - 1) := Int.mul_nonneg (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    have e : (m - 2) * (P - 1) = m * P - m - 2 * P + 2 := by grind
    omega

/-- Cyclic Diophantine exclusion: no integers `α β γ` satisfy the three box constraints. -/
theorem dio3 {m1 m2 m3 α β γ : Int} (hm1 : 2 ≤ m1) (hm2 : 2 ≤ m2) (hm3 : 2 ≤ m3)
    (h1l : -m1 ≤ 2 * (m1 * (α + β - 1)) - α) (h1r : 2 * (m1 * (α + β - 1)) - α ≤ m1)
    (h2l : -m2 ≤ 2 * (m2 * (β + γ - 1)) - β) (h2r : 2 * (m2 * (β + γ - 1)) - β ≤ m2)
    (h3l : -m3 ≤ 2 * (m3 * (γ + α - 1)) - γ) (h3r : 2 * (m3 * (γ + α - 1)) - γ ≤ m3) :
    False := by
  have c1 := dio_coord_bounds (P := α + β - 1) hm1 rfl
  have c2 := dio_coord_bounds (P := β + γ - 1) hm2 rfl
  have c3 := dio_coord_bounds (P := γ + α - 1) hm3 rfl
  generalize m1 * (α + β - 1) = X1 at *
  generalize m2 * (β + γ - 1) = X2 at *
  generalize m3 * (γ + α - 1) = X3 at *
  rcases c1 with c1 | c1 | c1 <;> rcases c2 with c2 | c2 | c2 <;> rcases c3 with c3 | c3 | c3 <;> omega

end ArithTest
