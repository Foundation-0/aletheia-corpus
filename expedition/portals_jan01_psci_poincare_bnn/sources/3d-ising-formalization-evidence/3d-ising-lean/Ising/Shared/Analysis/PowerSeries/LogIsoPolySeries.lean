import Ising.Shared.Pressure.Convergence.IsoCoeffBound

/-!
# The logarithm of `isoPoly G` is the sum of its formal logarithm on `[0, 1/100)`
-/

open scoped Polynomial

namespace Ising3D

/-- `isoPoly G` is positive at nonnegative real arguments. -/
theorem eval₂_isoPoly_pos (G : Finset Bond) (t : ℝ) (ht : 0 ≤ t) :
    0 < Polynomial.eval₂ (Int.castRingHom ℝ) t (isoPoly G) := by
  rw [isoPoly, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_X_pow]
  have h := Finset.single_le_sum (f := fun E : Finset Bond ↦ t ^ (E.card / 2))
    (fun E _ ↦ pow_nonneg ht _) (empty_mem_evenSubsets G)
  simp only [Finset.card_empty, Nat.zero_div, pow_zero] at h
  linarith

/-- A real power series with coefficients `O(nᵏ 100ⁿ)` converges absolutely on `|x| < 1/100`. -/
theorem summable_norm_mul_pow_of_bound (a : ℕ → ℝ) (K : ℝ) (k : ℕ)
    (ha : ∀ n, |a n| ≤ K * ((n : ℝ) ^ k * 100 ^ n)) (x : ℝ) (hx : |x| < 1 / 100) :
    Summable fun n ↦ ‖a n * x ^ n‖ := by
  have hq : ‖100 * |x|‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  refine Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left K) fun n ↦ ?_
  rw [norm_norm, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
  calc |a n| * |x| ^ n ≤ K * ((n : ℝ) ^ k * 100 ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg x) n)
    _ = K * ((n : ℝ) ^ k * (100 ^ n * |x| ^ n)) := by ring

/-- Termwise differentiation of a real power series with coefficients `O(100ⁿ)` on
`|x| < 1/100`. -/
theorem hasDerivAt_tsum_mul_pow (a : ℕ → ℝ) (K : ℝ) (ha : ∀ n, |a n| ≤ K * 100 ^ n)
    (x : ℝ) (hx : |x| < 1 / 100) :
    HasDerivAt (fun y ↦ ∑' n, a n * y ^ n) (∑' n, a n * (n * x ^ (n - 1))) x := by
  set r : ℝ := (|x| + 1 / 100) / 2 with hr
  have hr0 : 0 < r := by positivity
  have hxr : |x| < r := by linarith
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (ha 0)
  have hq : ‖100 * r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hsum : Summable fun n ↦ a n * x ^ n :=
    (summable_norm_mul_pow_of_bound a K 0 (fun n ↦ by simpa using ha n) x hx).of_norm
  clear_value r
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-r) r) (y₀ := x)
    (g := fun n y ↦ a n * y ^ n) (g' := fun n y ↦ a n * (n * y ^ (n - 1)))
    (u := fun n : ℕ ↦ K / r * ((n : ℝ) ^ 1 * (100 * r) ^ n))
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (a n)) (fun n y hy ↦ ?_)
    (abs_lt.mp hxr) hsum (abs_lt.mp hxr)
  rcases n with _ | m
  · simp
  · have hy' : |y| ≤ r := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel, Nat.abs_cast]
    calc |a (m + 1)| * (((m + 1 : ℕ) : ℝ) * |y| ^ m)
        ≤ K * 100 ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
          refine mul_le_mul (ha _) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' m)
            (by positivity)
      _ = K / r * ((((m + 1 : ℕ) : ℝ)) ^ 1 * (100 * r) ^ (m + 1)) := by
          rw [div_mul_eq_mul_div, eq_div_iff hr0.ne']
          ring

/-- The constant coefficient of the isotropic logarithm vanishes. -/
theorem coeff_zero_rename_logSeries (G : Finset Bond) :
    PowerSeries.coeff 0 (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) :
      PowerSeries ℚ) = 0 := by
  rw [rename_logSeries, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hP0 : PowerSeries.constantCoeff
      (((isoPoly G).map (Int.castRingHom ℚ) : ℚ[X]) : PowerSeries ℚ) = 1 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_map, coeff_zero_isoPoly, map_one]
  refine PowerSeries.constantCoeff_subst_eq_zero ?_ _ PowerSeries.constantCoeff_log
  rw [map_sub, map_one, sub_eq_zero]
  exact hP0

/-- Coefficientwise form of `X P' = P · X F'` for `F = log P`, `P = isoPoly G`. -/
theorem natCast_mul_coeff_isoPoly_eq (G : Finset Bond) (n : ℕ) :
    (n : ℝ) * ((isoPoly G).coeff n : ℝ) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((isoPoly G).coeff ij.1 : ℝ) * (ij.2 * ((PowerSeries.coeff ij.2
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ) : ℚ) : ℝ)) := by
  have key : (n : ℚ) * ((isoPoly G).coeff n : ℚ) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      ((isoPoly G).coeff ij.1 : ℚ) * (ij.2 * PowerSeries.coeff ij.2
        (MvPowerSeries.rename (fun _ : Fin 3 ↦ ()) (logSeries G) : PowerSeries ℚ)) := by
    rw [rename_logSeries]
    set Pq : ℚ[X] := (isoPoly G).map (Int.castRingHom ℚ) with hPq
    set F : PowerSeries ℚ := (PowerSeries.log ℚ).subst ((Pq : PowerSeries ℚ) - 1) with hF
    have hPq0 : PowerSeries.constantCoeff (Pq : PowerSeries ℚ) = 1 := by
      rw [Polynomial.constantCoeff_coe, hPq, Polynomial.coeff_map, coeff_zero_isoPoly, map_one]
    have hF0 : PowerSeries.constantCoeff F = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero
        (by rw [map_sub, map_one, sub_eq_zero]; exact hPq0) _ PowerSeries.constantCoeff_log
    have hexp : (PowerSeries.exp ℚ).subst F = (Pq : PowerSeries ℚ) :=
      exp_log_subst_eq_self (σ := Unit) hPq0
    have hchain : PowerSeries.derivative (Pq : PowerSeries ℚ) =
        (Pq : PowerSeries ℚ) * PowerSeries.derivative F := by
      rw [← hexp, PowerSeries.derivative_subst (PowerSeries.HasSubst.of_constantCoeff_zero' hF0),
        PowerSeries.derivative_exp]
    have hc : ∀ m, Pq.coeff m = ((isoPoly G).coeff m : ℚ) := fun m ↦ by simp [hPq]
    rcases n with _ | m
    · simp
    · rw [Finset.Nat.sum_antidiagonal_succ']
      have h := congrArg (PowerSeries.coeff m) hchain
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
      simp only [Polynomial.coeff_coe, PowerSeries.coeff_derivative, hc] at h
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      rw [mul_comm, Nat.cast_succ, h]
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      push_cast
      ring
  exact_mod_cast key

/-- For `0 ≤ t < 1/100`, `log (isoPoly G)(t)` is the sum of the series whose coefficients are
those of the formal logarithm. -/
theorem hasSum_log_isoPoly (G : Finset Bond) (t : ℝ) (ht0 : 0 ≤ t) (ht : t < 1 / 100) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
      (logSeries G) : PowerSeries ℚ) : ℚ) : ℝ) * t ^ n)
      (Real.log (Polynomial.eval₂ (Int.castRingHom ℝ) t (isoPoly G))) := by
  have hC := natCast_mul_coeff_isoPoly_eq G
  have hc0 := coeff_zero_rename_logSeries G
  have hc := abs_coeff_rename_logSeries_le G
  set c : ℕ → ℝ := fun n ↦ ((PowerSeries.coeff n (MvPowerSeries.rename (fun _ : Fin 3 ↦ ())
    (logSeries G) : PowerSeries ℚ) : ℚ) : ℝ) with hc_def
  set N := (isoPoly G).natDegree with hN
  set p : ℕ → ℝ := fun n ↦ ((isoPoly G).coeff n : ℝ) with hp_def
  set P : ℝ → ℝ := fun y ↦ Polynomial.eval₂ (Int.castRingHom ℝ) y (isoPoly G) with hP_def
  set f : ℝ → ℝ := fun y ↦ ∑' n, c n * y ^ n with hf_def
  set D : ℝ → ℝ := fun y ↦ ∑' n, c n * (n * y ^ (n - 1)) with hD_def
  set P' : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.range (N + 1), p n * (n * y ^ (n - 1)) with hP'_def
  have hc0' : c 0 = 0 := by simp [hc_def, hc0]
  have hPsum : ∀ y : ℝ, P y = ∑ n ∈ Finset.range (N + 1), p n * y ^ n := fun y ↦ by
    simp only [hP_def, Polynomial.eval₂_eq_sum_range, eq_intCast, hp_def, hN]
  have hp : ∀ n ∉ Finset.range (N + 1), p n = 0 := fun n hn ↦ by
    have hn' : N < n := by simpa using hn
    simp [hp_def, Polynomial.coeff_eq_zero_of_natDegree_lt hn']
  have hderivP : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have hfun : P = fun y ↦ ∑ n ∈ Finset.range (N + 1), p n * y ^ n := funext hPsum
    rw [hfun]
    exact HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n x).const_mul (p n)
  have hderivf : ∀ x : ℝ, |x| < 1 / 100 → HasDerivAt f (D x) x :=
    fun x hx ↦ hasDerivAt_tsum_mul_pow c _ hc x hx
  -- the identity `P · D = P'` on `(0, 1/100)`
  have hid : ∀ s : ℝ, 0 < s → s < 1 / 100 → P s * D s = P' s := by
    intro s hs hs1
    have hsa : |s| < 1 / 100 := by rwa [abs_of_pos hs]
    have hE : s * D s = ∑' n, (n * c n) * s ^ n := by
      rw [hD_def, ← tsum_mul_left]
      congr 1
      funext n
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have hP's : s * P' s = ∑ n ∈ Finset.range (N + 1), (n * p n) * s ^ n := by
      rw [hP'_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h1 : Summable fun n ↦ ‖p n * s ^ n‖ :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by simp [hp n hn]
    have h2 : Summable fun n ↦ ‖(n * c n) * s ^ n‖ := by
      refine summable_norm_mul_pow_of_bound (fun n ↦ n * c n) (G.card : ℝ) 1 (fun n ↦ ?_) s hsa
      rw [abs_mul, Nat.abs_cast, pow_one]
      calc (n : ℝ) * |c n| ≤ n * ((G.card : ℝ) * 100 ^ n) :=
            mul_le_mul_of_nonneg_left (hc n) (Nat.cast_nonneg n)
        _ = _ := by ring
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
    have hPs : ∑' n, p n * s ^ n = P s := by
      rw [hPsum, tsum_eq_sum fun n hn ↦ by simp [hp n hn]]
    have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        p kl.1 * s ^ kl.1 * ((kl.2 * c kl.2) * s ^ kl.2) = (n * p n) * s ^ n := by
      intro n
      rw [hC n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      simp only [hc_def, hp_def]
      ring
    simp only [hterm] at hcauchy
    rw [hPs, tsum_eq_sum (f := fun n : ℕ ↦ (n : ℝ) * p n * s ^ n)
      fun n hn ↦ by simp [hp n hn], ← hP's, ← hE] at hcauchy
    apply mul_left_cancel₀ hs.ne'
    rw [← hcauchy]
    ring
  -- integrate `(log P - f)' = 0` on `[0, t]`
  have hsumt : Summable fun n ↦ c n * t ^ n :=
    (summable_norm_mul_pow_of_bound c _ 0 (fun n ↦ by simpa using hc n) t
      (by rwa [abs_of_nonneg ht0])).of_norm
  have hf0 : f 0 = 0 := by
    change ∑' n, c n * (0 : ℝ) ^ n = 0
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [hc0']
  have hP0 : P 0 = 1 := by
    simp [hP_def, Polynomial.eval₂_at_zero, coeff_zero_isoPoly]
  suffices h : Real.log (P t) = f t by
    change HasSum (fun n ↦ c n * t ^ n) (Real.log (P t))
    rw [h]
    exact hsumt.hasSum
  rcases ht0.eq_or_lt with rfl | htpos
  · rw [hP0, hf0, Real.log_one]
  set g : ℝ → ℝ := fun y ↦ Real.log (P y) - f y with hg_def
  have hg : ∀ x ∈ Set.Icc 0 t, HasDerivAt g (P' x / P x - D x) x := by
    intro x hx
    have hPx : P x ≠ 0 := (eval₂_isoPoly_pos G x hx.1).ne'
    exact ((hderivP x).log hPx).sub (hderivf x (by rw [abs_of_nonneg hx.1]; linarith [hx.2]))
  obtain ⟨ξ, -, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) htpos
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      have h := hg x ⟨hx.1.le, hx.2.le⟩
      have hPx : P x ≠ 0 := (eval₂_isoPoly_pos G x hx.1.le).ne'
      rwa [← hid x hx.1 (hx.2.trans ht), mul_div_cancel_left₀ _ hPx, sub_self] at h
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hP0, hf0, Real.log_one, sub_zero]
  rw [hg0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hξeq
  rcases hξeq with h | h
  · simpa [hg_def, sub_eq_zero] using h
  · exact absurd h htpos.ne'

end Ising3D
