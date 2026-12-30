import Computability
set_option autoImplicit false
noncomputable section
open Door13
namespace Door13Application

/-- Explicit epsilon version, allowing arbitrary integral y. -/
theorem hall_epsilon {ε : ℝ} {k x : ℕ} (hk : 1 ≤ k)
    (room : 7 ≤ 2 * (k + 6 : ℝ) * ε) (hx : X0 k < x)
    (y : ℤ) (hne : (x : ℤ)^3 ≠ y^2) :
    (x : ℝ) ^ (1/2-ε) < |(x : ℝ)^3 - (y : ℝ)^2| := by
  have hx0 : 0 < x := by omega
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx0
  have he : 0 < ε := pos_of_mul_pos_right (by linarith : 0 < 2 * (k+6 : ℝ) * ε) (by positivity)
  have ysq : (y.natAbs : ℝ)^2 = (y : ℝ)^2 := by simp
  rw [← ysq]
  by_cases hz : y.natAbs = 0
  · rw [hz,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (by positivity)]
    have hx2 : 1 < x := lt_of_le_of_lt (show 1 ≤ X0 k from Nat.pow_pos (Nat.pow_pos (Nat.two_pow_pos _))) hx
    rw [← Real.rpow_natCast (x : ℝ) 3]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hx2) (by linarith)
  let d := ((x : ℤ)^3 - y^2).natAbs
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have gap : Gap x y.natAbs d := by
    have eq' : (↑(y.natAbs ^ 2) : ℤ) = y^2 := by simp
    have eqx : (↑(x^3) : ℤ) = (x : ℤ)^3 := by push_cast; rfl
    unfold Gap d
    omega
  have h := threshold_all hk hx (Nat.pos_of_ne_zero hz) hd gap
  have dd : |(x : ℝ)^3-(y.natAbs : ℝ)^2| = (d : ℝ) := by
    simp [d]
  rw [dd]
  have ht : 0 < (2*(k+6) : ℕ) := by omega
  apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by positivity) _) (by positivity) ht.ne').mp
  rw [← Real.rpow_mul_natCast (by positivity)]
  refine lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx1
    (show (1/2-ε)*(↑(2*(k+6) : ℕ) : ℝ) ≤ (↑(k-1 : ℕ) : ℝ) by
      rw [Nat.cast_sub hk]; push_cast; linarith)) ?_
  rw [Real.rpow_natCast]
  exact_mod_cast h

theorem hall_forall {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ x : ℕ, X0 k < x → ∀ y : ℤ, (x : ℤ)^3 ≠ y^2 →
      (x : ℝ) ^ (1/2-ε) < |(x : ℝ)^3 - (y : ℝ)^2| := by
  let k := ⌈7/(2*ε)⌉₊ + 1
  have h := (div_le_iff₀ (by positivity : 0 < 2*ε)).mp (Nat.le_ceil (7/(2*ε)))
  have room : 7 ≤ 2*(k+6 : ℝ)*ε := by unfold k; push_cast; linarith
  exact ⟨k,fun _ hx y hne => hall_epsilon (by unfold k; omega) room hx y hne⟩

end Door13Application

#print axioms Door13Application.hall_epsilon
#print axioms Door13Application.hall_forall
