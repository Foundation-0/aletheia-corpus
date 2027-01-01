import Ising.Shared.Analysis.PowerSeries.MvLogCoeffBound
import Ising.Shared.Lattice.Series.HalfPolyReal

/-!
# The logarithm of the even-subgraph polynomial along a real ray inside a zero-free polydisc
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- A real power series with coefficients `O(nᵏ rⁿ)` converges absolutely on `r |x| < 1`. -/
theorem summable_norm_mul_pow_of_rate (a : ℕ → ℝ) (K r : ℝ) (k : ℕ) (hr : 0 ≤ r)
    (ha : ∀ n, |a n| ≤ K * ((n : ℝ) ^ k * r ^ n)) (x : ℝ) (hx : r * |x| < 1) :
    Summable fun n ↦ ‖a n * x ^ n‖ := by
  have hq : ‖r * |x|‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine Summable.of_norm_bounded
    ((summable_pow_mul_geometric_of_norm_lt_one k hq).mul_left K) fun n ↦ ?_
  rw [norm_norm, norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow]
  calc |a n| * |x| ^ n ≤ K * ((n : ℝ) ^ k * r ^ n) * |x| ^ n :=
        mul_le_mul_of_nonneg_right (ha n) (pow_nonneg (abs_nonneg x) n)
    _ = K * ((n : ℝ) ^ k * (r ^ n * |x| ^ n)) := by ring

/-- Termwise differentiation of a real power series with coefficients `O(rⁿ)` on
`r |x| < 1`. -/
theorem hasDerivAt_tsum_mul_pow_of_rate (a : ℕ → ℝ) (K r : ℝ) (hr : 0 ≤ r)
    (ha : ∀ n, |a n| ≤ K * r ^ n) (x : ℝ) (hx : r * |x| < 1) :
    HasDerivAt (fun y ↦ ∑' n, a n * y ^ n) (∑' n, a n * (n * x ^ (n - 1))) x := by
  obtain ⟨R, hxR, hrR⟩ : ∃ R : ℝ, |x| < R ∧ r * R < 1 := by
    rcases hr.eq_or_lt with rfl | hr'
    · exact ⟨|x| + 1, by linarith, by simp⟩
    · obtain ⟨R, h1, h2⟩ := exists_between (show |x| < 1 / r by
        rw [lt_div_iff₀ hr']
        linarith [mul_comm r |x|])
      exact ⟨R, h1, by rwa [lt_div_iff₀ hr', mul_comm] at h2⟩
  have hR0 : 0 < R := (abs_nonneg x).trans_lt hxR
  have hK : 0 ≤ K := by simpa using (abs_nonneg _).trans (ha 0)
  have hq : ‖r * R‖ < 1 := by
    rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsum : Summable fun n ↦ a n * x ^ n :=
    (summable_norm_mul_pow_of_rate a K r 0 hr (fun n ↦ by simpa using ha n) x hx).of_norm
  refine hasDerivAt_tsum_of_isPreconnected (t := Set.Ioo (-R) R) (y₀ := x)
    (g := fun n y ↦ a n * y ^ n) (g' := fun n y ↦ a n * (n * y ^ (n - 1)))
    (u := fun n : ℕ ↦ K / R * ((n : ℝ) ^ 1 * (r * R) ^ n))
    ((summable_pow_mul_geometric_of_norm_lt_one 1 hq).mul_left _) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ ↦ (hasDerivAt_pow n y).const_mul (a n)) (fun n y hy ↦ ?_)
    (abs_lt.mp hxR) hsum (abs_lt.mp hxR)
  rcases n with _ | m
  · simp
  · have hy' : |y| ≤ R := (abs_lt.mpr hy).le
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.add_sub_cancel, Nat.abs_cast]
    calc |a (m + 1)| * (((m + 1 : ℕ) : ℝ) * |y| ^ m)
        ≤ K * r ^ (m + 1) * (((m + 1 : ℕ) : ℝ) * R ^ m) := by
          refine mul_le_mul (ha _) ?_ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy' m)
            (by positivity)
      _ = K / R * ((((m + 1 : ℕ) : ℝ)) ^ 1 * (r * R) ^ (m + 1)) := by
          rw [div_mul_eq_mul_div, eq_div_iff hR0.ne']
          ring

/-- On a real ray strictly inside the zero-free polydisc (scaled by `θ > 0`), the degree-`n`
part of the formal logarithm is bounded by `|G| θⁿ`. -/
theorem abs_sum_coeff_logSeries_line_le (G : Finset Bond) (ρ : Fin 3 → ℝ)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (θ : ℝ) (hθ : 0 < θ) (t : Fin 3 → ℝ) (ht0 : ∀ d, 0 ≤ t d) (ht : ∀ d, t d ≤ θ * ρ d)
    (n : ℕ) :
    |∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ e d| ≤
      G.card * θ ^ n := by
  have hl : ∀ d, ‖((t d / θ : ℝ) : ℂ)‖ ≤ ρ d := by
    intro d
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (ht0 d) hθ.le),
      div_le_iff₀ hθ]
    linarith [ht d]
  have h := norm_sum_coeff_logSeries_line_le G ρ hzf (fun d ↦ ((t d / θ : ℝ) : ℂ)) hl n
  have heq : ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
      ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ e d =
      θ ^ n * ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℝ) * ∏ d, (t d / θ) ^ e d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag] at he
    have hprod : ∏ d, t d ^ e d = θ ^ n * ∏ d, (t d / θ) ^ e d := by
      rw [← he.1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun d _ ↦ ?_
      rw [← mul_pow, mul_div_cancel₀ _ hθ.ne']
    rw [hprod]
    ring
  rw [heq, abs_mul, abs_of_pos (pow_pos hθ n), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ.le n)
  convert h using 1
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

/-- Coefficientwise form of `X Q' = Q · X F'` for the formal logarithm `F = log Q` of a complex
polynomial `Q` with constant coefficient `1`. -/
theorem natCast_mul_coeff_eq_sum_log_subst (Q : ℂ[X]) (hQ : Q.coeff 0 = 1) (n : ℕ) :
    (n : ℂ) * Q.coeff n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Q.coeff ij.1 *
      (ij.2 * PowerSeries.coeff ij.2 ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1))) := by
  have hg0 : PowerSeries.constantCoeff ((Q : ℂ⟦X⟧) - 1) = 0 := by
    rw [map_sub, map_one, Polynomial.constantCoeff_coe, hQ, sub_self]
  have hg : PowerSeries.HasSubst ((Q : ℂ⟦X⟧) - 1) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hinv : (PowerSeries.derivative (PowerSeries.log ℂ)).subst ((Q : ℂ⟦X⟧) - 1) *
      (Q : ℂ⟦X⟧) = 1 := by
    have h := congrArg (PowerSeries.substAlgHom (R := ℂ) hg)
      (PowerSeries.derivative_log_mul_one_add_X (A := ℂ))
    rw [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hg, add_sub_cancel] at h
    exact h
  have hchain : PowerSeries.derivative (Q : ℂ⟦X⟧) = (Q : ℂ⟦X⟧) *
      PowerSeries.derivative ((PowerSeries.log ℂ).subst ((Q : ℂ⟦X⟧) - 1)) := by
    rw [PowerSeries.derivative_subst hg, map_sub, PowerSeries.derivative_one, sub_zero]
    linear_combination (-PowerSeries.derivative (Q : ℂ⟦X⟧)) * hinv
  rcases n with _ | m
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ']
    have h := congrArg (PowerSeries.coeff m) hchain
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_derivative] at h
    simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
    rw [mul_comm, Nat.cast_succ, h]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    push_cast
    ring

/-- The even-subgraph polynomial on the real ray through `t`, expanded in the real parts of the
coefficients of `linePoly`. -/
theorem aeval_halfPoly_line_eq_sum (G : Finset Bond) (t : Fin 3 → ℝ) (s : ℝ) :
    MvPolynomial.aeval (fun d ↦ t d * s) (halfPoly G) =
      ∑ n ∈ Finset.range ((linePoly G fun d ↦ (t d : ℂ)).natDegree + 1),
        ((linePoly G fun d ↦ (t d : ℂ)).coeff n).re * s ^ n := by
  have h := eval_linePoly G (fun d ↦ (t d : ℂ)) (s : ℂ)
  have hcast : MvPolynomial.aeval (fun d ↦ (t d : ℂ) * (s : ℂ)) (halfPoly G) =
      ((MvPolynomial.aeval (fun d ↦ t d * s) (halfPoly G) : ℝ) : ℂ) := by
    have hfun : (fun d ↦ (t d : ℂ) * (s : ℂ)) = (algebraMap ℝ ℂ) ∘ fun d ↦ t d * s := by
      funext d
      simp
    rw [hfun, MvPolynomial.aeval_algebraMap_apply, Complex.coe_algebraMap]
  rw [hcast, Polynomial.eval_eq_sum_range] at h
  apply_fun Complex.re at h
  rw [Complex.ofReal_re] at h
  rw [← h, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]

/-- Along the ray through a nonnegative real point `t` strictly inside a zero-free polydisc,
the logarithm of the even-subgraph polynomial is the sum of the degree-`n` parts of its formal
logarithm. -/
theorem hasSum_log_halfPoly_line (G : Finset Bond) (ρ : Fin 3 → ℝ) (hρ : ∀ d, 0 < ρ d)
    (hzf : ∀ z : Fin 3 → ℂ, (∀ d, ‖z d‖ ≤ ρ d) → MvPolynomial.aeval z (halfPoly G) ≠ 0)
    (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (t : Fin 3 → ℝ) (ht0 : ∀ d, 0 ≤ t d)
    (ht : ∀ d, t d ≤ θ * ρ d) :
    HasSum (fun n : ℕ ↦ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
        ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ e d)
      (Real.log (MvPolynomial.aeval t (halfPoly G))) := by
  set L : ℕ → ℝ := fun n ↦ ∑ e ∈ (Finset.univ : Finset (Fin 3)).finsuppAntidiag n,
    ((MvPowerSeries.coeff e (logSeries G) : ℚ) : ℝ) * ∏ d, t d ^ e d with hL_def
  set Qc : ℂ[X] := linePoly G fun d ↦ (t d : ℂ) with hQc
  set F : ℂ⟦X⟧ := (PowerSeries.log ℂ).subst ((Qc : ℂ⟦X⟧) - 1) with hF
  have hQc0 : Qc.coeff 0 = 1 := coeff_zero_linePoly G _
  have hLF : ∀ n, PowerSeries.coeff n F = (L n : ℂ) := by
    intro n
    rw [hF, hQc, ← subst_lineSubst_logSeries, coeff_subst_lineSubst]
    simp only [hL_def]
    push_cast
    rfl
  set q : ℕ → ℝ := fun n ↦ (Qc.coeff n).re with hq_def
  set N := Qc.natDegree with hN
  have hC : ∀ n : ℕ, (n : ℝ) * q n = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
      q ij.1 * (ij.2 * L ij.2) := by
    intro n
    have h := congrArg Complex.re (natCast_mul_coeff_eq_sum_log_subst Qc hQc0 n)
    simp only [← hF, hLF, Complex.re_sum] at h
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul] at h
    refine h.trans (Finset.sum_congr rfl fun ij _ ↦ ?_)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_mul_ofReal]
  have hL0 : L 0 = 0 := by
    have hg0 : PowerSeries.constantCoeff ((Qc : ℂ⟦X⟧) - 1) = 0 := by
      rw [map_sub, map_one, Polynomial.constantCoeff_coe, hQc0, sub_self]
    have h : PowerSeries.coeff 0 F = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact PowerSeries.constantCoeff_subst_eq_zero hg0 _ PowerSeries.constantCoeff_log
    rw [hLF] at h
    exact_mod_cast h
  set r : ℝ := (θ + 1) / 2 with hr_def
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by linarith
  have hLb : ∀ n, |L n| ≤ G.card * r ^ n :=
    abs_sum_coeff_logSeries_line_le G ρ hzf r hr0 t ht0 fun d ↦ (ht d).trans
      (mul_le_mul_of_nonneg_right (by linarith) (hρ d).le)
  set P : ℝ → ℝ := fun s ↦ MvPolynomial.aeval (fun d ↦ t d * s) (halfPoly G) with hP_def
  set f : ℝ → ℝ := fun y ↦ ∑' n, L n * y ^ n with hf_def
  set D : ℝ → ℝ := fun y ↦ ∑' n, L n * (n * y ^ (n - 1)) with hD_def
  set P' : ℝ → ℝ := fun y ↦ ∑ n ∈ Finset.range (N + 1), q n * (n * y ^ (n - 1)) with hP'_def
  have hPsum : ∀ y : ℝ, P y = ∑ n ∈ Finset.range (N + 1), q n * y ^ n :=
    aeval_halfPoly_line_eq_sum G t
  have hPpos : ∀ y : ℝ, 0 ≤ y → 0 < P y := fun y hy ↦
    zero_lt_one.trans_le (one_le_aeval_halfPoly G _ fun d ↦ mul_nonneg (ht0 d) hy)
  have hq : ∀ n ∉ Finset.range (N + 1), q n = 0 := fun n hn ↦ by
    have hn' : N < n := by simpa using hn
    simp [hq_def, Polynomial.coeff_eq_zero_of_natDegree_lt hn']
  have hderivP : ∀ x : ℝ, HasDerivAt P (P' x) x := by
    intro x
    have hfun : P = fun y ↦ ∑ n ∈ Finset.range (N + 1), q n * y ^ n := funext hPsum
    rw [hfun]
    exact HasDerivAt.fun_sum fun n _ ↦ (hasDerivAt_pow n x).const_mul (q n)
  have hderivf : ∀ x : ℝ, r * |x| < 1 → HasDerivAt f (D x) x :=
    fun x hx ↦ hasDerivAt_tsum_mul_pow_of_rate L _ r hr0.le hLb x hx
  -- the identity `P · D = P'` on `(0, 1)`
  have hid : ∀ s : ℝ, 0 < s → s < 1 → P s * D s = P' s := by
    intro s hs hs1
    have hsa : r * |s| < 1 := by
      rw [abs_of_pos hs]
      nlinarith
    have hE : s * D s = ∑' n, (n * L n) * s ^ n := by
      rw [hD_def, ← tsum_mul_left]
      congr 1
      funext n
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have hP's : s * P' s = ∑ n ∈ Finset.range (N + 1), (n * q n) * s ^ n := by
      rw [hP'_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rcases n with _ | m
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    have h1 : Summable fun n ↦ ‖q n * s ^ n‖ :=
      summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by simp [hq n hn]
    have h2 : Summable fun n ↦ ‖(n * L n) * s ^ n‖ := by
      refine summable_norm_mul_pow_of_rate (fun n ↦ n * L n) (G.card : ℝ) r 1 hr0.le
        (fun n ↦ ?_) s hsa
      rw [abs_mul, Nat.abs_cast, pow_one]
      calc (n : ℝ) * |L n| ≤ n * ((G.card : ℝ) * r ^ n) :=
            mul_le_mul_of_nonneg_left (hLb n) (Nat.cast_nonneg n)
        _ = _ := by ring
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
    have hPs : ∑' n, q n * s ^ n = P s := by
      rw [hPsum, tsum_eq_sum fun n hn ↦ by simp [hq n hn]]
    have hterm : ∀ n, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        q kl.1 * s ^ kl.1 * ((kl.2 * L kl.2) * s ^ kl.2) = (n * q n) * s ^ n := by
      intro n
      rw [hC n, Finset.sum_mul]
      refine Finset.sum_congr rfl fun kl hkl ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
      rw [← hkl, pow_add]
      ring
    simp only [hterm] at hcauchy
    rw [hPs, tsum_eq_sum (f := fun n : ℕ ↦ (n : ℝ) * q n * s ^ n)
      fun n hn ↦ by simp [hq n hn], ← hP's, ← hE] at hcauchy
    apply mul_left_cancel₀ hs.ne'
    rw [← hcauchy]
    ring
  -- integrate `(log P - f)' = 0` on `[0, 1]`
  have hsum1 : Summable L := by
    have h := (summable_norm_mul_pow_of_rate L _ r 0 hr0.le (fun n ↦ by simpa using hLb n) 1
      (by rw [abs_one, mul_one]; exact hr1)).of_norm
    simpa using h
  have hf0 : f 0 = 0 := by
    change ∑' n, L n * (0 : ℝ) ^ n = 0
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp [hL0]
  have hf1 : f 1 = ∑' n, L n := by simp [hf_def]
  have hP0 : P 0 = 1 := by
    rw [hPsum, Finset.sum_eq_single 0 (fun n _ hn ↦ by simp [hn]) (by simp)]
    simp [hq_def, hQc0]
  have hP1 : P 1 = MvPolynomial.aeval t (halfPoly G) := by simp [hP_def]
  suffices h : Real.log (P 1) = f 1 by
    rw [← hP1, h, hf1]
    exact hsum1.hasSum
  set g : ℝ → ℝ := fun y ↦ Real.log (P y) - f y with hg_def
  have hg : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (P' x / P x - D x) x := by
    intro x hx
    exact ((hderivP x).log (hPpos x hx.1).ne').sub
      (hderivf x (by rw [abs_of_nonneg hx.1]; nlinarith [hx.2]))
  obtain ⟨ξ, -, hξeq⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) zero_lt_one
    (fun x hx ↦ (hg x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
      have h := hg x ⟨hx.1.le, hx.2.le⟩
      rwa [← hid x hx.1 hx.2, mul_div_cancel_left₀ _ (hPpos x hx.1.le).ne', sub_self] at h
  have hg0 : g 0 = 0 := by
    simp only [hg_def, hP0, hf0, Real.log_one, sub_zero]
  rw [hg0, sub_zero, sub_zero, div_one, eq_comm] at hξeq
  simpa [hg_def, sub_eq_zero] using hξeq

end Ising3D
