/-- Exponential modes of `chi x'' + eta x' + J L x = 0` on a graph. -/
theorem telegrapher_mode {n : Type*} [Fintype n] (L : Matrix n n ℂ) {u : n → ℂ} (hu : u ≠ 0)
    {lam : ℂ} (hL : L.mulVec u = lam • u) (χ η J z : ℂ) :
    χ • (z ^ 2 • u) + η • (z • u) + J • L.mulVec u = 0 ↔ χ * z ^ 2 + η * z + J * lam = 0 := by
  have e : χ • (z ^ 2 • u) + η • (z • u) + J • L.mulVec u
      = (χ * z ^ 2 + η * z + J * lam) • u := by
    rw [hL]; ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, smul_eq_zero, or_iff_left hu]

/-- No friction makes a mode relax faster than `sqrt (J lam / chi)`. -/
theorem relaxation_rate_bound {χ η K : ℝ} (hχ : 0 < χ) (hK : 0 < K) :
    ∃ z : ℂ, (χ : ℂ) * z ^ 2 + η * z + K = 0 ∧ -√(K / χ) ≤ z.re := by
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ.ne'
  obtain ⟨w, hw⟩ := exists_complex_sqrt (((η / (2 * χ)) ^ 2 - K / χ : ℝ) : ℂ)
  have hw' : w ^ 2 = (η / (2 * χ)) ^ 2 - K / χ := by rw [hw]; push_cast; ring
  set b : ℂ := ((η / (2 * χ) : ℝ) : ℂ) with hb
  have hb' : b = η / (2 * χ) := by rw [hb]; push_cast; ring
  have r1 : (χ : ℂ) * (-b + w) ^ 2 + η * (-b + w) + K = 0 := by
    have : (χ : ℂ) * (-b + w) ^ 2 + η * (-b + w) + K
        = χ * (w ^ 2 - ((η / (2 * χ)) ^ 2 - K / χ)) := by rw [hb']; field_simp; ring
    rw [this, hw', sub_self, mul_zero]
  have r2 : (χ : ℂ) * (-b - w) ^ 2 + η * (-b - w) + K = 0 := by
    have : (χ : ℂ) * (-b - w) ^ 2 + η * (-b - w) + K
        = χ * (w ^ 2 - ((η / (2 * χ)) ^ 2 - K / χ)) := by rw [hb']; field_simp; ring
    rw [this, hw', sub_self, mul_zero]
  by_contra hcon
  push Not at hcon
  have h1 := hcon _ r1
  have h2 := hcon _ r2
  set m := √(K / χ) with hm
  have hm0 : 0 < m := Real.sqrt_pos.2 (by positivity)
  have hm2 : m ^ 2 = K / χ := Real.sq_sqrt (by positivity)
  have hprod : (-b + w) * (-b - w) = ((m ^ 2 : ℝ) : ℂ) := by
    rw [hm2]
    have : (-b + w) * (-b - w) = b ^ 2 - w ^ 2 := by ring
    rw [this, hw', hb']; push_cast; ring
  have hn := congrArg norm hprod
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  have a1 : m < ‖-b + w‖ := by
    have := Complex.abs_re_le_norm (-b + w)
    have := neg_abs_le (-b + w).re
    linarith
  have a2 : m < ‖-b - w‖ := by
    have := Complex.abs_re_le_norm (-b - w)
    have := neg_abs_le (-b - w).re
    linarith
  nlinarith [mul_lt_mul'' a1 a2 hm0.le hm0.le]

/-- Critical damping of the lowest mode is optimal for the whole network: with
`eta = 2 sqrt (chi K1)` every mode `K >= K1` relaxes at rate at least `sqrt (K1 / chi)`. -/
theorem optimal_damping_attained {χ K1 K : ℝ} (hχ : 0 < χ) (hK1 : 0 < K1) (hK : K1 ≤ K) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + ((2 * √(χ * K1) : ℝ) : ℂ) * z + (K : ℂ) = 0) :
    z.re = -√(K1 / χ) := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  set r := √(χ * K1) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = χ * K1 := Real.sq_sqrt (by positivity)
  have hs : √(K1 / χ) = r / χ := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; linarith
  have key : χ * z.re + r = 0 := by
    rcases mul_eq_zero.1 h2 with h0 | h0
    · rw [h0] at h1
      have : (χ * z.re + r) ^ 2 = χ * (K1 - K) := by nlinarith
      have h3 : (χ * z.re + r) ^ 2 ≤ 0 := by rw [this]; nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))
    · linarith
  rw [hs]; field_simp; linarith

/-- Light cone of a local update: after `n` steps the value at `i` depends only on data
within `n` hops, so no local rule beats the graph diameter. -/
theorem local_update_cone {ι S : Type*} (R : ι → ι → Prop) (F : (ι → S) → ι → S)
    (hF : ∀ x y i, x i = y i → (∀ j, R i j → x j = y j) → F x i = F y i)
    (B : ℕ → ι → ι → Prop) (hB0 : ∀ i, B 0 i i)
    (hBmono : ∀ n i j, B n i j → B (n + 1) i j)
    (hBstep : ∀ n i j l, R i j → B n j l → B (n + 1) i l) (n : ℕ) :
    ∀ x y i, (∀ j, B n i j → x j = y j) → F^[n] x i = F^[n] y i := by
  induction n with
  | zero => intro x y i h; exact h i (hB0 i)
  | succ n ih =>
    intro x y i h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine hF _ _ i (ih x y i fun j hj => h j (hBmono n i j hj)) fun j hij => ?_
    exact ih x y j fun l hl => h l (hBstep n i j l hij hl)

/-- The hypotheses `IsISM` are inhabited by a genuine motion: a collective turn whose rate
decays as `exp (-eta t / chi)`. -/
theorem collective_turn {N : Type*} [Fintype N] {χ η J a : ℝ} (hχ : χ ≠ 0) (hη : η ≠ 0)
    (W : N → N → ℝ) :
    IsISM χ η J W
      (fun _ t => ![Real.cos (-(χ / η) * a * Real.exp (-(η / χ) * t)),
        Real.sin (-(χ / η) * a * Real.exp (-(η / χ) * t)), 0])
      (fun _ t => ![0, 0, χ * (a * Real.exp (-(η / χ) * t))]) := by
  have he : ∀ t, HasDerivAt (fun t => Real.exp (-(η / χ) * t))
      (Real.exp (-(η / χ) * t) * -(η / χ)) t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (-(η / χ))).exp
  refine planar_graph_reduction (θ := fun _ t => -(χ / η) * a * Real.exp (-(η / χ) * t))
    (ω := fun _ t => a * Real.exp (-(η / χ) * t)) hχ (fun _ t => ?_) (fun _ t => ?_)
  · refine ((he t).const_mul (-(χ / η) * a)).congr_deriv ?_
    field_simp
  · refine ((he t).const_mul a).congr_deriv ?_
    simp; field_simp
