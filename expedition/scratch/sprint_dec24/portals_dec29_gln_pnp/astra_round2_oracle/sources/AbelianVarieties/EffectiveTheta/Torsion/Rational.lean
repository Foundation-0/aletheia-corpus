import AbelianVarieties.EffectiveTheta.Torsion.Sections

namespace ThetaBound

open AnalyticThetaSeries.K AnalyticThetaSeries.K.ThetaTorsionValues Matrix Height

theorem logHeight_congr {L ι : Type} [Field L] [NumberField L] {x y : ι → L}
    (h : ∀ (v : AbsoluteValue L ℝ) i, v (x i) = v (y i)) : logHeight x = logHeight y := by
  classical
  have e : x = 0 ↔ y = 0 := by
    simp only [funext_iff, Pi.zero_apply, ← (AbsoluteValue.trivial (R := L) (S := ℝ)).eq_zero, h]
  by_cases hx : x = 0
  · rw [hx, e.1 hx]
  · simp only [logHeight_eq_log_mulHeight, mulHeight_eq hx, mulHeight_eq (mt e.2 hx), h]

theorem ex_int_mul (n : ℤ) (t : ℂ) : ex (n * t) = ex t ^ n := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

theorem point_torsion {ν : Type} [Fintype ν] [DecidableEq ν] {Ω : Matrix ν ν ℂ} (h : InSiegelHalfSpace₂ Ω) {N M : ℕ} (M₀ : M ≠ 0)
    (hM : N ∣ M) (l : (ν → ℤ) × (ν → ℤ)) (b : ThetaIndex ν N) :
    ∃ (n : ℤ) (r : ThetaIndex ν M), point N Ω (torsion M l) b = ex (1 / M ^ 2) ^ n * nulls M Ω r := by
  have := NeZero.mk M₀
  obtain ⟨j, hj⟩ := hM
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  obtain ⟨u, hu⟩ : ∃ u, pt b = (M : ℝ)⁻¹ • lat u := ⟨(j : ℤ) • up b, by
    rw [pt_eq, lat_smul, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  obtain ⟨r, hr⟩ := red (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : ThetaIndex ν M) = 0 from rfl, zero_add, zero_add] at hq
  have e : torsion M l + pt b = pt r + lat q := by
    rw [torsion, hu, ← smul_add, ← lat_add, hq, lat_add, lat_smul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← pt_eq]
  refine ⟨u.1 ⬝ᵥ l.2 - u.2 ⬝ᵥ l.1 + M ^ 2 * (q.1 ⬝ᵥ q.2) - M * (q.1 ⬝ᵥ (up r).2 - q.2 ⬝ᵥ (up r).1), r, ?_⟩
  rw [point_eq_tr h, tr, e, thetaSeriesValue_add_lat h, ← ex_int, ← ex_add, ← mul_assoc, ← ex_add, ← ex_int_mul, nulls]
  congr 2
  rw [hu, pt_eq r, torsion, sym_smul_left, sym_smul_right, sym_smul_right, sym_lat, sym_lat]
  push_cast
  field_simp
  ring

theorem torsionRational : TorsionRational := by
  intro g N M L _ _ z M₀ hM l
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, κ₀, hκ⟩ := z.represents
  choose n r hr using point_torsion z.siegel M₀ hM l
  have ζ₁ : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← ex_int_mul, ex_congr (t := 0) 1 (by push_cast; field_simp; ring),
      ex_zero])
  refine ⟨fun b => ζ ^ n b * z.y (r b), ⟨κ, κ₀, funext fun b => ?_⟩, ?_⟩
  · simp only [hr, hκ, Pi.smul_apply, Function.comp_apply, map_mul, map_zpow₀, hζ, smul_eq_mul]
    ring
  · refine (logHeight_congr fun v b => ?_).trans_le (logHeight_comp_le r z.y)
    have : v ζ = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) (n := 2 * M ^ 2) (by positivity)).1 (by
      rw [← v.map_pow, ζ₁, v.map_one])
    simp [this]

end ThetaBound
