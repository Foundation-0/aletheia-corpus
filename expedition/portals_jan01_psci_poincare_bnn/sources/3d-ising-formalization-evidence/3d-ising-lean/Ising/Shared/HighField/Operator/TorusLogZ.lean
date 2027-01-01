import Ising.Shared.HighField.Operator.Definitions

/-!
# AOO construction, stage S6 (finite torus): the radial logarithm and real parameters

Analytic facts about the radial logarithm `aooLogZL` of the layer partition function that do not
use the row algebra:

* `|α_i(n)| ≤ |z|` for `w ∈ [0, 1]` (`norm_aooAlphaL_le`);
* `aooTorus_exp_aooLogZL_of_ne_zero`: if `Z_L(tU; n) ≠ 0` for `t ∈ [0, 1]` (and `|z| < 1`),
  then `exp (aooLogZL L w z U n) = Z_L(U; n)`: at `t = 0`,
  `Z_L(0; n) = ∏_i (1 + α_i(n))`, and `t ↦ Z_L(tU; n) e^{-φ(t)}` has zero derivative, `φ(t)`
  being the radial primitive up to `t`;
* at real parameters (`z = x ≥ 0` real, real potential): the activities and `Z_L` are real,
  `Z_L > 0` (`aooTorusZR_pos`), the radial logarithm is real (`aooLogZL_im_eq_zero`) and is the
  real logarithm of `Z_L` (`aooLogZL_ofReal`), and `R_L` preserves real coefficient families
  (`aooRL_im_eq_zero`).
-/

open Finset

namespace Ising3D

variable (L : ℕ) [NeZero L]

omit [NeZero L] in
/-- `|α_i(n)| ≤ |z|` for `w ∈ [0, 1]`. -/
theorem norm_aooAlphaL_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (z : ℂ) (i : AooTL L)
    (n : Finset (AooTL L)) : ‖aooAlphaL L w z i n‖ ≤ ‖z‖ := by
  unfold aooAlphaL
  rw [norm_mul, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_)
  split_ifs
  · simp
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ hw0 hw1

/-- At the zero potential the layer partition function factorises:
`Z_L(0; n) = ∏_i (1 + α_i(n))`. -/
theorem aooZL_zero (w : ℝ) (z : ℂ) (n : Finset (AooTL L)) :
    aooZL L w z (fun _ ↦ 0) n = ∏ i : AooTL L, (1 + aooAlphaL L w z i n) := by
  unfold aooZL
  rw [Finset.prod_one_add, Finset.powerset_univ]
  simp

/-- The radial derivative of the layer partition function: for every real `t`,
`(d/dt) Z_L(tU; n) = Σ_ξ U(ξ) e^{tU(ξ)} ∏_{i ∈ ξ} α_i(n)`, the numerator of the integrand of
`aooLogZL`. -/
theorem aooTorus_hasDerivAt_aooZL (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ aooZL L w z (fun ξ ↦ (s : ℂ) * U ξ) n)
      (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
        ∏ i ∈ ξ, aooAlphaL L w z i n)) t := by
  unfold aooZL
  refine HasDerivAt.fun_sum fun ξ _ ↦ ?_
  have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * U ξ) (U ξ) t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const (U ξ)
  have h2 := (h1.cexp).mul_const (∏ i ∈ ξ, aooAlphaL L w z i n)
  convert h2 using 1
  ring

/-- **The radial logarithm is a logarithm**: if `Z_L(tU; n) ≠ 0` for all `t ∈ [0, 1]`, then
`exp (aooLogZL L w z U n) = Z_L(U; n)` (for `w ∈ [0, 1]`, `|z| < 1`). -/
theorem aooTorus_exp_aooLogZL_of_ne_zero {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ}
    (hz : ‖z‖ < 1) {U : Finset (AooTL L) → ℂ} {n : Finset (AooTL L)}
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, aooZL L w z (fun ξ ↦ (t : ℂ) * U ξ) n ≠ 0) :
    Complex.exp (aooLogZL L w z U n) = aooZL L w z U n := by
  -- the partition function `g`, its derivative `N` and the constant `S` of the logarithm
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℂ, g = fun t : ℝ ↦ aooZL L w z (fun ξ ↦ (t : ℂ) * U ξ) n := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℂ, N = fun t : ℝ ↦ ∑ ξ : Finset (AooTL L),
      U ξ * (Complex.exp ((t : ℂ) * U ξ) * ∏ i ∈ ξ, aooAlphaL L w z i n) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℂ, S = ∑ i : AooTL L, Complex.log (1 + aooAlphaL L w z i n) :=
    ⟨_, rfl⟩
  have hgd : ∀ t, HasDerivAt g (N t) t := fun t ↦ by
    rw [hg, hN]
    exact aooTorus_hasDerivAt_aooZL L w z U n t
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun t ↦ (hgd t).continuousAt
  have hNc : Continuous N := by
    rw [hN]
    fun_prop
  -- the clamp to `[0, 1]`
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun t ↦ max 0 (min 1 t) := ⟨_, rfl⟩
  have hcc : Continuous c := by
    rw [hc]
    fun_prop
  have hcm : ∀ t, c t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hc]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcid : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t = t := fun t ht ↦ by
    rw [hc]
    simp only
    rw [min_eq_right ht.2, max_eq_right ht.1]
  -- the clamped integrand and the radial primitive
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℂ, F = fun t ↦ N (c t) / g (c t) := ⟨_, rfl⟩
  have hFc : Continuous F := by
    rw [hF]
    exact (hNc.comp hcc).div (hgc.comp hcc) fun t ↦ by
      have := hne _ (hcm t)
      rwa [hg]
  have hFid : ∀ t ∈ Set.Icc (0 : ℝ) 1, F t = N t / g t := fun t ht ↦ by
    rw [hF]
    simp only
    rw [hcid t ht]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun t ↦ S + ∫ s in (0 : ℝ)..t, F s := ⟨_, rfl⟩
  have hφd : ∀ t, HasDerivAt φ (F t) t := fun t ↦ by
    rw [hφ]
    exact (hFc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add S
  -- `h = g e^{-φ}` has zero derivative on `[0, 1]`
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℂ, h = fun t ↦ g t * Complex.exp (-φ t) := ⟨_, rfl⟩
  have hhd : ∀ t, HasDerivAt h (N t * Complex.exp (-φ t) +
      g t * (Complex.exp (-φ t) * (-F t))) t := fun t ↦ by
    rw [hh]
    exact (hgd t).mul ((hφd t).neg.cexp)
  have hhc : ContinuousOn h (Set.Icc 0 1) := fun t _ ↦
    (hhd t).continuousAt.continuousWithinAt
  have hh0 : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt h 0 (Set.Ici t) t := fun t ht ↦ by
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have hgt : g t ≠ 0 := by
      have := hne t ht'
      rwa [hg]
    have h0 : N t * Complex.exp (-φ t) + g t * (Complex.exp (-φ t) * (-F t)) = 0 := by
      rw [hFid t ht']
      field_simp
      ring
    exact (h0 ▸ hhd t).hasDerivWithinAt
  have h10 : h 1 = h 0 := constant_of_has_deriv_right_zero hhc hh0 1 (by simp)
  -- the value at `t = 0`
  have hS1 : Complex.exp S = ∏ i : AooTL L, (1 + aooAlphaL L w z i n) := by
    rw [hS, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ Complex.exp_log fun h0 ↦ ?_
    have h1 : aooAlphaL L w z i n = -1 := by linear_combination h0
    have h2 := norm_aooAlphaL_le L hw0 hw1 z i n
    rw [h1, norm_neg, norm_one] at h2
    linarith
  have hg0 : g 0 = ∏ i : AooTL L, (1 + aooAlphaL L w z i n) := by
    rw [hg, ← aooZL_zero]
    simp
  have hφ0 : φ 0 = S := by
    rw [hφ]
    simp
  have hφ1 : φ 1 = aooLogZL L w z U n := by
    rw [hφ, hS]
    unfold aooLogZL
    simp only
    congr 1
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [hFid t ht, hN, hg]
  have hg1 : g 1 = aooZL L w z U n := by
    rw [hg]
    simp
  have key : g 1 * Complex.exp (-φ 1) = 1 := by
    have h1 := h10
    rw [hh] at h1
    simp only at h1
    rw [h1, hφ0, hg0, ← hS1, ← Complex.exp_add]
    simp
  rw [← hφ1, ← hg1]
  calc Complex.exp (φ 1) = g 1 * Complex.exp (-φ 1) * Complex.exp (φ 1) := by
        rw [key, one_mul]
    _ = g 1 := by
        rw [mul_assoc, ← Complex.exp_add]
        simp

/-! ### Real parameters -/

/-- The activity `α_i(n)` at a real activity parameter `x`, as a real number. -/
noncomputable def aooTorusAlphaR (w x : ℝ) (i : AooTL L) (n : Finset (AooTL L)) : ℝ :=
  x * ∏ j : Fin 3,
    if i + (((aooDir j).1 : ZMod L), ((aooDir j).2 : ZMod L)) ∈ n then 1 else w ^ 2

omit [NeZero L] in
/-- The activity at a real parameter is the real activity. -/
theorem aooAlphaL_ofReal (w x : ℝ) (i : AooTL L) (n : Finset (AooTL L)) :
    aooAlphaL L w (x : ℂ) i n = (aooTorusAlphaR L w x i n : ℂ) := by
  unfold aooAlphaL aooTorusAlphaR
  rw [Complex.ofReal_mul, Complex.ofReal_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

omit [NeZero L] in
/-- The real activity is nonnegative for `x ≥ 0`. -/
theorem aooTorusAlphaR_nonneg (w : ℝ) {x : ℝ} (hx : 0 ≤ x) (i : AooTL L)
    (n : Finset (AooTL L)) : 0 ≤ aooTorusAlphaR L w x i n := by
  unfold aooTorusAlphaR
  refine mul_nonneg hx (Finset.prod_nonneg fun j _ ↦ ?_)
  split_ifs
  · exact zero_le_one
  · positivity

/-- The layer partition function `Z_L(u; n)` of a real potential `u` at a real activity
parameter `x`, as a real number. -/
noncomputable def aooTorusZR (w x : ℝ) (u : Finset (AooTL L) → ℝ) (n : Finset (AooTL L)) : ℝ :=
  ∑ ξ : Finset (AooTL L), Real.exp (u ξ) * ∏ i ∈ ξ, aooTorusAlphaR L w x i n

/-- The layer partition function at real parameters is the real partition function. -/
theorem aooZL_ofReal (w x : ℝ) (u : Finset (AooTL L) → ℝ) (n : Finset (AooTL L)) :
    aooZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n = (aooTorusZR L w x u n : ℂ) := by
  unfold aooZL aooTorusZR
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_prod]
  simp only [aooAlphaL_ofReal]

/-- The real partition function is positive for `x ≥ 0`. -/
theorem aooTorusZR_pos (w : ℝ) {x : ℝ} (hx : 0 ≤ x) (u : Finset (AooTL L) → ℝ)
    (n : Finset (AooTL L)) : 0 < aooTorusZR L w x u n := by
  unfold aooTorusZR
  refine Finset.sum_pos' (fun ξ _ ↦ mul_nonneg (Real.exp_pos _).le
    (Finset.prod_nonneg fun i _ ↦ aooTorusAlphaR_nonneg L w hx i n)) ⟨∅, Finset.mem_univ _, ?_⟩
  simp [Real.exp_pos]

/-- The potential of a real coefficient family is real. -/
theorem aooPotOf_im_eq_zero {Uh : Finset (AooTL L) → ℂ} (hUh : ∀ A, (Uh A).im = 0)
    (ξ : Finset (AooTL L)) : (aooPotOf L Uh ξ).im = 0 := by
  unfold aooPotOf
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun A _ ↦ hUh A

/-- At a real activity `x` and a real potential `U`, the integrand of the radial logarithm at
a real time `t` is the coercion of the real number
`(Σ_ξ u(ξ) e^{t u(ξ)} ∏_{i ∈ ξ} α_i(n)) / Z_L(t u; n)`, `u = Re U`. -/
theorem aooTorus_logIntegrand_ofReal (w x : ℝ) {U : Finset (AooTL L) → ℂ}
    (hU : ∀ ξ, (U ξ).im = 0) (n : Finset (AooTL L)) (t : ℝ) :
    (∑ ξ : Finset (AooTL L), U ξ * (Complex.exp ((t : ℂ) * U ξ) *
        ∏ i ∈ ξ, aooAlphaL L w (x : ℂ) i n)) / aooZL L w (x : ℂ) (fun ξ ↦ (t : ℂ) * U ξ) n =
      (((∑ ξ : Finset (AooTL L), (U ξ).re * (Real.exp (t * (U ξ).re) *
        ∏ i ∈ ξ, aooTorusAlphaR L w x i n)) /
          aooTorusZR L w x (fun ξ ↦ t * (U ξ).re) n : ℝ) : ℂ) := by
  have hUr : ∀ ξ, ((U ξ).re : ℂ) = U ξ := fun ξ ↦ Complex.ext (by simp) (by simp [hU ξ])
  have hZ : aooZL L w (x : ℂ) (fun ξ ↦ (t : ℂ) * U ξ) n =
      (aooTorusZR L w x (fun ξ ↦ t * (U ξ).re) n : ℂ) := by
    rw [← aooZL_ofReal]
    congr 1
    funext ξ
    rw [Complex.ofReal_mul, hUr ξ]
  rw [hZ, Complex.ofReal_div, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_prod, hUr ξ]
  simp only [aooAlphaL_ofReal]

/-- The radial logarithm of a real potential at a real activity `x ≥ 0` is real. -/
theorem aooLogZL_im_eq_zero {w x : ℝ} (hx : 0 ≤ x) {U : Finset (AooTL L) → ℂ}
    (hU : ∀ ξ, (U ξ).im = 0) (n : Finset (AooTL L)) :
    (aooLogZL L w (x : ℂ) U n).im = 0 := by
  unfold aooLogZL
  have h1 : ∑ i : AooTL L, (Complex.log (1 + aooAlphaL L w (x : ℂ) i n)).im = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hpos : 0 ≤ 1 + aooTorusAlphaR L w x i n := by
      linarith [aooTorusAlphaR_nonneg L w hx i n]
    rw [aooAlphaL_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_log hpos, Complex.ofReal_im]
  rw [Complex.add_im, Complex.im_sum, h1, zero_add]
  simp only [aooTorus_logIntegrand_ofReal L w x hU n]
  rw [intervalIntegral.integral_ofReal, Complex.ofReal_im]

/-- **The radial logarithm at real parameters** is the real logarithm of the positive number
`Z_L(u; n)` (for `w ∈ [0, 1]`, `0 ≤ x < 1`). -/
theorem aooLogZL_ofReal {w x : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hx0 : 0 ≤ x) (hx1 : x < 1)
    (u : Finset (AooTL L) → ℝ) (n : Finset (AooTL L)) :
    aooLogZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n = (Real.log (aooTorusZR L w x u n) : ℂ) := by
  have hexp : Complex.exp (aooLogZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n) =
      (aooTorusZR L w x u n : ℂ) := by
    rw [← aooZL_ofReal]
    refine aooTorus_exp_aooLogZL_of_ne_zero L hw0 hw1 ?_ fun t _ ↦ ?_
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]
      exact hx1
    · have hfun : (fun ξ ↦ (t : ℂ) * (u ξ : ℂ)) = fun ξ ↦ ((t * u ξ : ℝ) : ℂ) := by
        funext ξ
        rw [Complex.ofReal_mul]
      rw [hfun, aooZL_ofReal]
      exact_mod_cast (aooTorusZR_pos L w hx0 _ n).ne'
  have him : (aooLogZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n).im = 0 :=
    aooLogZL_im_eq_zero L hx0 (fun ξ ↦ Complex.ofReal_im _) n
  obtain ⟨r, hr⟩ : ∃ r : ℝ, aooLogZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n = (r : ℂ) :=
    ⟨(aooLogZL L w (x : ℂ) (fun ξ ↦ (u ξ : ℂ)) n).re, Complex.ext (by simp) (by simp [him])⟩
  rw [hr] at hexp ⊢
  rw [← Complex.ofReal_exp] at hexp
  have hrexp : Real.exp r = aooTorusZR L w x u n := Complex.ofReal_injective hexp
  rw [← hrexp, Real.log_exp]

/-- `R_L` at a real activity `x ≥ 0` maps real coefficient families to real coefficient
families. -/
theorem aooRL_im_eq_zero {w x : ℝ} (hx : 0 ≤ x) {Uh : Finset (AooTL L) → ℂ}
    (hUh : ∀ A, (Uh A).im = 0) (A : Finset (AooTL L)) :
    (aooRL L w (x : ℂ) Uh A).im = 0 := by
  unfold aooRL
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  have h1 : ∀ B, (aooLogZL L w (x : ℂ) (aooPotOf L Uh) B).im = 0 := fun B ↦
    aooLogZL_im_eq_zero L hx (aooPotOf_im_eq_zero L hUh) B
  have h2 : ((-1 : ℂ) ^ (A.card - B.card)).im = 0 := by
    rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [Complex.mul_im, Complex.sub_im, h1, h1, h2]
  simp

end Ising3D
