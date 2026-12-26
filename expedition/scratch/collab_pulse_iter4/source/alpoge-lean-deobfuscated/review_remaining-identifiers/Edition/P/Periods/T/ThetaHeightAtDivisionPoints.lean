/- Reading edition
Expresses theta coordinates at division points through higher-level theta values and roots
of unity to bound their logarithmic height by the original coordinate height.
-/

import P.Periods.T.ThetaConstantsAsLineBundleSections

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Height

theorem log_height_eq_of_abs_eq {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem ex_int_mul (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem theta_division_eq_phase_mul_value {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : CellAssignment Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : LayeredIndex ν N) :
    ∃ (n : ℤ) (r : LayeredIndex ν M), trivialAbelianVariety N Ω (scaledShiftPoint M l) b = ex (1 / M ^ 2) ^ n * thetaNullValue M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, point2 b = (M : ℝ)⁻¹ • localShiftPoint u := ⟨(j : ℤ) • up b, by
    rw [torsionPoint_eq_inv_smul, latticePoint_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := reduce2 (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : LayeredIndex ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaledShiftPoint M l + point2 b = point2 r + localShiftPoint q := by
    rw [scaledShiftPoint, hu, ← smul_add, ← latticePoint_add, hq, latticePoint_add, latticePoint_zsmul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← torsionPoint_eq_inv_smul]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [theta_const_eq_translate h, translateWitt, e, theta_lattice_shift h, ← ex_intCast, ← ex_add, ← mul_assoc, ← ex_add, ← ex_int_mul, thetaNullValue]
  congr 2
  rw [hu, torsionPoint_eq_inv_smul r, scaledShiftPoint, sym_smul_left, sym_smul_right, sym_smul_right, sym_latticePoint, sym_latticePoint]
  push_cast
  field_simp
  ring

theorem theta_height_at_division_points : TorsionValueHeightBound := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, hKappa, hκ⟩ := z.hMatchesClass
  choose n r hr using theta_division_eq_phase_mul_value z.siegelProof M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul, ex_eq_of_sub_even (t := 0) 1 (by push_cast; field_simp; ring),
      ex_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, hKappa, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (log_height_eq_of_abs_eq fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end PeriodLatticeRealization
