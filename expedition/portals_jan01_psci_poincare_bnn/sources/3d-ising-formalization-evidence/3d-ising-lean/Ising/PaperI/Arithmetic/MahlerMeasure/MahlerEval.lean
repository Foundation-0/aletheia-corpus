import Ising.Shared.Lattice.Periods.CubicPhiMain

/-!
# Evaluating the lattice return product inside its disc of convergence

Let `u_m = cubicReturn m` and `Φ = Σ_n c_n t^n = exp(-Σ_{m ≥ 1} u_m t^m / m)` (`cubicPhi`).
Since `u_m ≤ 6^m` (`combR_mahler_cubicReturn_le`), the recursion
`(n + 1) c_{n+1} = -Σ_{i+j=n} u_{i+1} c_j` (`combR_mahler_coeff_rec`) gives `|c_n| ≤ 6^n`
(`combR_mahler_coeff_abs_le`). For `|y| < 1/6` let `F(y) = Σ_n c_n y^n` and
`U(y) = Σ_{m ≥ 1} u_m y^m / m` (`combR_mahlerU`). Differentiating termwise,
`F' = -U' F`, so `F e^U` has derivative zero on the disc and equals its value `1` at `0`. Hence
(`combR_mahler_phi_hasSum`) `Σ_n c_n y^n = exp(-U(y))` for `|y| < 1/6`.
-/

open PowerSeries

namespace Ising3D

/-- There are at most `6^m` closed walks of length `m` on `ℤ³`. -/
theorem combR_mahler_cubicReturn_le (m : ℕ) : (cubicReturn m : ℝ) ≤ 6 ^ m := by
  have h : cubicReturn m ≤ 6 ^ m := by
    calc cubicReturn m ≤ (Finset.univ : Finset (Fin m → Fin 3 × Bool)).card :=
          Finset.card_filter_le _ _
      _ = 6 ^ m := by simp [Finset.card_univ, Fintype.card_prod]
  exact_mod_cast h

/-- The coefficient recursion of `Φ` over `ℝ`: `(n + 1) c_{n+1} = -Σ_{i+j=n} u_{i+1} c_j`. -/
theorem combR_mahler_coeff_rec (n : ℕ) :
    ((n : ℝ) + 1) * ((coeff (n + 1) cubicPhi : ℤ) : ℝ) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        (cubicReturn (p.1 + 1) : ℝ) * ((coeff p.2 cubicPhi : ℤ) : ℝ) := by
  have h := cubicPhi_coeff_rec (n + 1)
  rw [Finset.Nat.sum_antidiagonal_succ] at h
  simp only [↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero,
    and_false] at h
  have h2 := congrArg (fun z : ℤ ↦ (z : ℝ)) h
  push_cast at h2
  exact h2

/-- `|c_n| ≤ 6^n` for the coefficients of `Φ`. -/
theorem combR_mahler_coeff_abs_le (n : ℕ) : |((coeff n cubicPhi : ℤ) : ℝ)| ≤ 6 ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, cubicPhi_constantCoeff]
    | succ n =>
      have h := combR_mahler_coeff_rec n
      have hb : |∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (cubicReturn (p.1 + 1) : ℝ) * ((coeff p.2 cubicPhi : ℤ) : ℝ)| ≤
          ((n : ℝ) + 1) * 6 ^ (n + 1) := by
        calc _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
              |(cubicReturn (p.1 + 1) : ℝ) * ((coeff p.2 cubicPhi : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal n, (6 : ℝ) ^ (n + 1) :=
              Finset.sum_le_sum fun p hp ↦ by
                have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                calc (cubicReturn (p.1 + 1) : ℝ) * |((coeff p.2 cubicPhi : ℤ) : ℝ)| ≤
                    6 ^ (p.1 + 1) * 6 ^ p.2 :=
                      mul_le_mul (combR_mahler_cubicReturn_le _) (ih p.2 (by omega))
                        (abs_nonneg _) (by positivity)
                  _ = 6 ^ (n + 1) := by
                      rw [← pow_add]
                      congr 1
                      omega
          _ = ((n : ℝ) + 1) * 6 ^ (n + 1) := by
              rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
              push_cast
              ring
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : ((n : ℝ) + 1) * |((coeff (n + 1) cubicPhi : ℤ) : ℝ)| ≤
          ((n : ℝ) + 1) * 6 ^ (n + 1) := by
        rw [← abs_of_pos hn, ← abs_mul, h, abs_neg, abs_of_pos hn]
        exact hb
      exact le_of_mul_le_mul_left h2 hn

/-- **Analytic evaluation of a logarithmic-derivative solution**: let `c, u : ℕ → ℝ` satisfy
`|c_n| ≤ 6^n`, `|u_m| ≤ 6^m`, `c_0 = 1` and `(n + 1) c_{n+1} = -Σ_{i+j=n} u_{i+1} c_j`. Then for
`|x| < 1/6`, `Σ_n c_n x^n = exp(-Σ_{m ≥ 0} u_{m+1} x^{m+1} / (m + 1))`. -/
theorem combR_mahler_hasSum_of_rec (c u : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 6 ^ n)
    (hu : ∀ m, |u m| ≤ 6 ^ m) (hc0 : c 0 = 1)
    (hrec : ∀ n : ℕ, ((n : ℝ) + 1) * c (n + 1) =
      -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, u (p.1 + 1) * c p.2)
    {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum (fun n ↦ c n * x ^ n)
      (Real.exp (-∑' m : ℕ, u (m + 1) * x ^ (m + 1) / ((m : ℝ) + 1))) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (|x| + 1 / 6) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hxρ : |x| < ρ := by rw [hρ]; linarith
  have h6ρ : 6 * ρ < 1 := by rw [hρ]; linarith
  have h6ρ0 : 0 ≤ 6 * ρ := by positivity
  have hys : ∀ y ∈ Metric.ball (0 : ℝ) ρ, |y| < ρ := fun y hy ↦ by
    simpa [Real.dist_eq] using hy
  have hxs : x ∈ Metric.ball (0 : ℝ) ρ := by simpa [Real.dist_eq] using hxρ
  have hgeo : Summable fun n : ℕ ↦ (6 * ρ) ^ n := summable_geometric_of_lt_one h6ρ0 h6ρ
  have hpre := (convex_ball (0 : ℝ) ρ).isPreconnected
  -- the series `F(y) = Σ c_n y^n`
  have hFb : ∀ y ∈ Metric.ball (0 : ℝ) ρ, ∀ n, ‖c n * y ^ n‖ ≤ (6 * ρ) ^ n := by
    intro y hy n
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    exact mul_le_mul (hc n) (pow_le_pow_left₀ (abs_nonneg _) (hys y hy).le n)
      (by positivity) (by positivity)
  have hFs : ∀ y ∈ Metric.ball (0 : ℝ) ρ, Summable fun n ↦ ‖c n * y ^ n‖ := fun y hy ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hFb y hy) hgeo
  have hdb : ∀ y ∈ Metric.ball (0 : ℝ) ρ, ∀ n : ℕ,
      ‖c n * ((n : ℝ) * y ^ (n - 1))‖ ≤ (n : ℝ) * (6 * ρ) ^ n / ρ := by
    intro y hy n
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      have e : ((k + 1 : ℕ) : ℝ) * (6 * ρ) ^ (k + 1) / ρ =
          6 ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * ρ ^ k) := by
        field_simp
        ring
      rw [e]
      exact mul_le_mul (hc _) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg y) (hys y hy).le k) (by positivity))
        (by positivity) (by positivity)
  have hdu : Summable fun n : ℕ ↦ (n : ℝ) * (6 * ρ) ^ n / ρ := by
    have h1 : ‖6 * ρ‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg h6ρ0]; exact h6ρ
    simpa only [pow_one] using (summable_pow_mul_geometric_of_norm_lt_one 1 h1).div_const ρ
  have hF : ∀ y ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt (fun z ↦ ∑' n, c n * z ^ n)
      (∑' n, c n * ((n : ℝ) * y ^ (n - 1))) y := fun y hy ↦
    hasDerivAt_tsum_of_isPreconnected (g := fun n z ↦ c n * z ^ n)
      (g' := fun n z ↦ c n * ((n : ℝ) * z ^ (n - 1))) hdu Metric.isOpen_ball hpre
      (fun n z _ ↦ (hasDerivAt_pow n z).const_mul (c n)) (fun n z hz ↦ hdb z hz n) hy
      (hFs y hy).of_norm hy
  -- the series `U(y) = Σ u_{m+1} y^{m+1} / (m + 1)`
  have hUb : ∀ y ∈ Metric.ball (0 : ℝ) ρ, ∀ m : ℕ, ‖u (m + 1) * y ^ m‖ ≤ 6 * (6 * ρ) ^ m := by
    intro y hy m
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |u (m + 1)| * |y| ^ m ≤ 6 ^ (m + 1) * ρ ^ m :=
          mul_le_mul (hu _) (pow_le_pow_left₀ (abs_nonneg _) (hys y hy).le m) (by positivity)
            (by positivity)
      _ = 6 * (6 * ρ) ^ m := by ring
  have hUs : ∀ y ∈ Metric.ball (0 : ℝ) ρ,
      Summable fun m : ℕ ↦ u (m + 1) * y ^ (m + 1) / ((m : ℝ) + 1) := by
    intro y hy
    refine Summable.of_norm_bounded ((hgeo.mul_left 6).mul_right ρ) fun m ↦ ?_
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hm, div_le_iff₀ hm]
    calc |u (m + 1)| * |y| ^ (m + 1) ≤ 6 ^ (m + 1) * ρ ^ (m + 1) :=
          mul_le_mul (hu _) (pow_le_pow_left₀ (abs_nonneg _) (hys y hy).le _) (by positivity)
            (by positivity)
      _ = 6 * (6 * ρ) ^ m * ρ * 1 := by ring
      _ ≤ 6 * (6 * ρ) ^ m * ρ * ((m : ℝ) + 1) := by
          gcongr
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hU : ∀ y ∈ Metric.ball (0 : ℝ) ρ,
      HasDerivAt (fun z ↦ ∑' m : ℕ, u (m + 1) * z ^ (m + 1) / ((m : ℝ) + 1))
        (∑' m : ℕ, u (m + 1) * y ^ m) y := by
    intro y hy
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (m : ℕ) (z : ℝ) ↦ u (m + 1) * z ^ (m + 1) / ((m : ℝ) + 1))
      (g' := fun m z ↦ u (m + 1) * z ^ m) (hgeo.mul_left 6) Metric.isOpen_ball hpre ?_
      (fun m z hz ↦ hUb z hz m) hy (hUs y hy) hy
    intro m z _
    have h := ((hasDerivAt_pow (m + 1) z).const_mul (u (m + 1))).div_const ((m : ℝ) + 1)
    convert h using 1
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  -- `F' = -U' F`
  have hode : ∀ y ∈ Metric.ball (0 : ℝ) ρ, (∑' n, c n * ((n : ℝ) * y ^ (n - 1))) +
      (∑' m : ℕ, u (m + 1) * y ^ m) * (∑' n, c n * y ^ n) = 0 := by
    intro y hy
    have h1 : Summable fun n ↦ c n * ((n : ℝ) * y ^ (n - 1)) :=
      Summable.of_norm_bounded hdu (hdb y hy)
    have h2 : Summable fun m : ℕ ↦ ‖u (m + 1) * y ^ m‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hUb y hy) (hgeo.mul_left 6)
    rw [h1.tsum_eq_zero_add, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h2 (hFs y hy)]
    have h3 : ∀ n : ℕ, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        u (kl.1 + 1) * y ^ kl.1 * (c kl.2 * y ^ kl.2) =
          -(c (n + 1) * (((n + 1 : ℕ) : ℝ) * y ^ (n + 1 - 1))) := by
      intro n
      have h4 : ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
          u (kl.1 + 1) * y ^ kl.1 * (c kl.2 * y ^ kl.2) =
            (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, u (kl.1 + 1) * c kl.2) * y ^ n := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun kl hkl ↦ ?_
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hkl, pow_add]
        ring
      have h5 := neg_eq_iff_eq_neg.2 (hrec n)
      rw [h4, ← h5, Nat.add_sub_cancel]
      push_cast
      ring
    simp only [h3, tsum_neg]
    simp
  -- `F e^U` is constant on the disc
  have hG : ∀ y ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt
      (fun z ↦ (∑' n, c n * z ^ n) *
        Real.exp (∑' m : ℕ, u (m + 1) * z ^ (m + 1) / ((m : ℝ) + 1))) 0 y := by
    intro y hy
    have h := (hF y hy).mul (hU y hy).exp
    convert h using 1
    linear_combination (-Real.exp (∑' m : ℕ, u (m + 1) * y ^ (m + 1) / ((m : ℝ) + 1))) *
      hode y hy
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero hpre
    (fun y hy ↦ (hG y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hG y hy).deriv) (Metric.mem_ball_self hρ0) hxs
  have hF0 : ∑' n, c n * (0 : ℝ) ^ n = 1 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [hc0]
  have hU0 : ∑' m : ℕ, u (m + 1) * (0 : ℝ) ^ (m + 1) / ((m : ℝ) + 1) = 0 := by simp
  simp only [hF0, hU0, Real.exp_zero, one_mul] at hconst
  have hval : ∑' n, c n * x ^ n =
      Real.exp (-∑' m : ℕ, u (m + 1) * x ^ (m + 1) / ((m : ℝ) + 1)) := by
    rw [Real.exp_neg]
    exact eq_inv_of_mul_eq_one_left hconst.symm
  rw [← hval]
  exact (hFs x hxs).of_norm.hasSum

/-- **Evaluation of the lattice return product**: for `|x| < 1/6`,
`Σ_n c_n x^n = exp(-Σ_{m ≥ 1} u_m x^m / m)`, where `Φ = Σ_n c_n t^n` and `u_m` is the number of
closed walks of length `m` on `ℤ³`. -/
theorem combR_mahler_phi_hasSum {x : ℝ} (hx : |x| < 1 / 6) :
    HasSum (fun n ↦ ((coeff n cubicPhi : ℤ) : ℝ) * x ^ n)
      (Real.exp (-∑' m : ℕ, (cubicReturn (m + 1) : ℝ) * x ^ (m + 1) / ((m : ℝ) + 1))) :=
  combR_mahler_hasSum_of_rec (fun n ↦ ((coeff n cubicPhi : ℤ) : ℝ))
    (fun m ↦ (cubicReturn m : ℝ)) combR_mahler_coeff_abs_le
    (fun m ↦ by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact combR_mahler_cubicReturn_le m)
    (by simp [coeff_zero_eq_constantCoeff_apply, cubicPhi_constantCoeff])
    combR_mahler_coeff_rec hx

end Ising3D
