import Ising.Shared.HighField.Operator.Moments

/-!
# AOO construction, stage S4: the operator `R` and the scalar `c`

On `w ∈ [0, 1]`, `|z| ≤ 1/32` the operator `R` maps the closed ball of radius `1/4` of the
interaction space into itself (`aooR_maps_ball`) and is a `1/2`-contraction there
(`aooR_lipschitz`), and the scalar `c` is `1`-Lipschitz there (`aooC_lipschitz`).

The bounds are obtained directly from the radial formulas, without the closedness of the
one-forms `ω`, `ν`. With `ρ = 21/43` and `C_Γ = 672/473`, on the ball `‖u‖ < 1/3`:

* `‖ω_u(v)‖ ≤ (ρ/2) ‖v‖`, `‖ω_u(v) - ω_{u'}(v)‖ ≤ (C_Γ/2) ‖u - u'‖ ‖v‖`, `ω_u` is additive;
* `|ν_u(v)| ≤ ρ ‖v‖`, `|ν_u(v) - ν_{u'}(v)| ≤ C_Γ ‖u - u'‖ ‖v‖`, `ν_u` is additive;
* `‖𝒟[log(1 + α₀)]‖ ≤ 7/50`.

For a form `Ω` with `‖Ω_u(v)‖ ≤ a ‖v‖` and base-point Lipschitz constant `b ‖v‖`, the radial
primitive `I(u) = ∫₀¹ Ω_{tu}(u) dt` satisfies, on the closed ball of radius `1/4`,
`‖I(u)‖ ≤ a ‖u‖` and `‖I(u) - I(v)‖ ≤ (a + b/4) ‖u - v‖`. This gives the invariant ball
(`7/50 + ρ/8 < 1/4`), the contraction constant `ρ/2 + C_Γ/8 < 1/2` and the scalar Lipschitz
constant `ρ + C_Γ/4 < 1`.
-/

namespace Ising3D

/-! ### Series with summable scalar coefficients -/

/-- A series `Σ_i a_i • g_i` with `|a_i| ≤ b_i`, `Σ b_i < ∞` and `‖g_i‖ ≤ M` converges, and
its sum is bounded by `(Σ_i b_i) M`. -/
theorem aoo_tsum_smul_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {a : ι → ℂ} {g : ι → E} {b : ι → ℝ} {M : ℝ} (hb : Summable b)
    (hab : ∀ i, ‖a i‖ ≤ b i) (hg : ∀ i, ‖g i‖ ≤ M) :
    Summable (fun i ↦ a i • g i) ∧ ‖∑' i, a i • g i‖ ≤ (∑' i, b i) * M := by
  have hle : ∀ i, ‖a i • g i‖ ≤ b i * M := fun i ↦ by
    rw [norm_smul]
    exact mul_le_mul (hab i) (hg i) (norm_nonneg _) ((norm_nonneg _).trans (hab i))
  have hsn : Summable fun i ↦ ‖a i • g i‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hb.mul_right M)
  refine ⟨hsn.of_norm, ?_⟩
  calc ‖∑' i, a i • g i‖ ≤ ∑' i, ‖a i • g i‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' i, b i * M := hsn.tsum_le_tsum hle (hb.mul_right M)
    _ = (∑' i, b i) * M := tsum_mul_right

/-- The orbit weights `v_A / |A|` are bounded by `|v_A|`. -/
theorem aoo_norm_coef_div_le (v : AooX) (A : AooRooted) :
    ‖(v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)‖ ≤
      ‖(v : lp (fun _ : AooRooted ↦ ℂ) 1) A‖ := by
  rw [norm_div, Complex.norm_natCast]
  exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 (Finset.card_pos.2 ⟨0, A.2⟩))

/-- The norm of a real multiple of an interaction. -/
theorem aoo_norm_real_smul (t : ℝ) (u : AooX) : ‖(t : ℂ) • u‖ = |t| * ‖u‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-! ### The one-form `ω` -/

section Forms

variable {w : ℝ} {z : ℂ}

/-- On the parameter domain, `‖𝒟[Γ_A(u)]‖ ≤ ρ/2 = 21/86`. -/
theorem norm_aooDop_aooMoments_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (A : AooNE) : ‖aooDop (aooMoments w z u A)‖ ≤ 21 / 86 := by
  have h1 := norm_aooDop_le_half (aooMoments w z u A)
  have h2 := norm_aooMoments_le hw0 hw1 hz hu A
  linarith

/-- On the parameter domain,
`‖𝒟[Γ_A(u)] - 𝒟[Γ_A(u')]‖ ≤ (C_Γ/2) ‖u - u'‖ = (336/473) ‖u - u'‖`. -/
theorem norm_aooDop_aooMoments_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (A : AooNE) :
    ‖aooDop (aooMoments w z u A) - aooDop (aooMoments w z u' A)‖ ≤
      336 / 473 * ‖u - u'‖ := by
  rw [← aooDop_sub]
  have h1 := norm_aooDop_le_half (aooMoments w z u A - aooMoments w z u' A)
  have h2 := norm_aooMoments_sub_le hw0 hw1 hz hu hu' A
  linarith

/-- The series defining `ω_u(v)` converges on the parameter domain. -/
theorem aooOmega_summable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) :
    Summable fun A : AooRooted ↦ ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
      aooDop (aooMoments w z u (aooRootedNE A)) :=
  (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ norm_aooDop_aooMoments_le hw0 hw1 hz hu (aooRootedNE A))).1

/-- `‖ω_u(v)‖ ≤ (ρ/2) ‖v‖ = (21/86) ‖v‖` on the parameter domain. -/
theorem norm_aooOmega_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) : ‖aooOmega w z u v‖ ≤ 21 / 86 * ‖v‖ := by
  have h := (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ norm_aooDop_aooMoments_le hw0 hw1 hz hu (aooRootedNE A))).2
  rw [← aooX_norm_eq, mul_comm] at h
  exact h

/-- `ω_u` is additive in its argument on the parameter domain. -/
theorem aooOmega_sub_right (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v v' : AooX) :
    aooOmega w z u v - aooOmega w z u v' = aooOmega w z u (v - v') := by
  unfold aooOmega
  rw [← (aooOmega_summable hw0 hw1 hz hu v).tsum_sub (aooOmega_summable hw0 hw1 hz hu v')]
  refine tsum_congr fun A ↦ ?_
  rw [aooX_sub_apply, sub_div]
  exact (sub_smul _ _ _).symm

/-- Base-point Lipschitz bound for `ω`:
`‖ω_u(v) - ω_{u'}(v)‖ ≤ (C_Γ/2) ‖u - u'‖ ‖v‖` on the parameter domain. -/
theorem norm_aooOmega_sub_left_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (v : AooX) :
    ‖aooOmega w z u v - aooOmega w z u' v‖ ≤ 336 / 473 * ‖u - u'‖ * ‖v‖ := by
  unfold aooOmega
  rw [← (aooOmega_summable hw0 hw1 hz hu v).tsum_sub (aooOmega_summable hw0 hw1 hz hu' v)]
  have hcongr : ∀ A : AooRooted,
      ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
          aooDop (aooMoments w z u (aooRootedNE A)) -
        ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
          aooDop (aooMoments w z u' (aooRootedNE A)) =
      ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) •
        (aooDop (aooMoments w z u (aooRootedNE A)) -
          aooDop (aooMoments w z u' (aooRootedNE A))) := fun A ↦ (smul_sub _ _ _).symm
  rw [tsum_congr hcongr]
  have h := (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ norm_aooDop_aooMoments_sub_le hw0 hw1 hz hu hu' (aooRootedNE A))).2
  rw [← aooX_norm_eq, mul_comm] at h
  exact h

/-! ### The one-form `ν` -/

/-- The series defining `ν_u(v)` converges on the parameter domain. -/
theorem aooNu_summable (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) :
    Summable fun A : AooRooted ↦ ((v : lp (fun _ : AooRooted ↦ ℂ) 1) A / (A.1.card : ℂ)) *
      aooAtZero (aooMoments w z u (aooRootedNE A)) :=
  (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ (norm_aooAtZero_le _).trans
      (norm_aooMoments_le hw0 hw1 hz hu (aooRootedNE A)))).1

/-- `|ν_u(v)| ≤ ρ ‖v‖ = (21/43) ‖v‖` on the parameter domain. -/
theorem norm_aooNu_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v : AooX) : ‖aooNu w z u v‖ ≤ 21 / 43 * ‖v‖ := by
  have h := (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ (norm_aooAtZero_le _).trans
      (norm_aooMoments_le hw0 hw1 hz hu (aooRootedNE A)))).2
  rw [← aooX_norm_eq, mul_comm] at h
  exact h

/-- `ν_u` is additive in its argument on the parameter domain. -/
theorem aooNu_sub_right (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {u : AooX}
    (hu : ‖u‖ < 1 / 3) (v v' : AooX) :
    aooNu w z u v - aooNu w z u v' = aooNu w z u (v - v') := by
  unfold aooNu
  rw [← (aooNu_summable hw0 hw1 hz hu v).tsum_sub (aooNu_summable hw0 hw1 hz hu v')]
  refine tsum_congr fun A ↦ ?_
  rw [← sub_mul, aooX_sub_apply, sub_div]

/-- Base-point Lipschitz bound for `ν`:
`|ν_u(v) - ν_{u'}(v)| ≤ C_Γ ‖u - u'‖ ‖v‖` on the parameter domain. -/
theorem norm_aooNu_sub_left_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (v : AooX) :
    ‖aooNu w z u v - aooNu w z u' v‖ ≤ 672 / 473 * ‖u - u'‖ * ‖v‖ := by
  unfold aooNu
  rw [← (aooNu_summable hw0 hw1 hz hu v).tsum_sub (aooNu_summable hw0 hw1 hz hu' v)]
  simp only [← mul_sub, ← aooAtZero_sub]
  have h := (aoo_tsum_smul_le (aooX_summable v) (aoo_norm_coef_div_le v)
    (fun A ↦ (norm_aooAtZero_le _).trans
      (norm_aooMoments_sub_le hw0 hw1 hz hu hu' (aooRootedNE A)))).2
  rw [← aooX_norm_eq, mul_comm] at h
  exact h

/-! ### The source term -/

/-- The source term is bounded: `‖𝒟[log(1 + α₀)]‖ ≤ 7/50` (from `‖α₀‖ ≤ 7/32` and
`‖𝒟 g‖ ≤ ‖g‖ / 2`). -/
theorem norm_aooSource_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) :
    ‖aooSource w z‖ ≤ 7 / 50 := by
  have hα : ‖aooAlpha w z 0‖ ≤ 7 / 32 := (norm_aooAlpha_le hw0 hw1 z 0).trans (by linarith)
  have hgeo : HasSum (fun r : ℕ ↦ (7 / 32 : ℝ) * (7 / 32) ^ r) (7 / 32 * (1 - 7 / 32)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hL : ‖∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1)‖ ≤
      7 / 32 * (1 - 7 / 32)⁻¹ := by
    refine tsum_of_norm_bounded hgeo fun r ↦ ?_
    have hc : ‖(-1 : ℂ) ^ r / (r + 1)‖ ≤ 1 := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, ← Nat.cast_add_one,
        Complex.norm_natCast]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos r) (by positivity)
    rw [norm_smul, ← pow_succ']
    calc ‖(-1 : ℂ) ^ r / (r + 1)‖ * ‖aooAlpha w z 0 ^ (r + 1)‖
        ≤ 1 * ‖aooAlpha w z 0‖ ^ (r + 1) :=
          mul_le_mul hc (norm_pow_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ (7 / 32) ^ (r + 1) := by
          rw [one_mul]
          exact pow_le_pow_left₀ (norm_nonneg _) hα _
  have h := norm_aooDop_le_half (∑' r : ℕ, ((-1 : ℂ) ^ r / (r + 1)) • aooAlpha w z 0 ^ (r + 1))
  unfold aooSource
  norm_num at hL
  linarith

end Forms

/-! ### Radial primitives -/

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : AooX → AooX → E} {a b : ℝ}

/-- Radial primitive of a bounded form: if `‖Ω_u(v)‖ ≤ a ‖v‖` on the ball `‖u‖ < 1/3`, then
`‖∫₀¹ Ω_{tu}(u) dt‖ ≤ a ‖u‖` for `‖u‖ ≤ 1/4`. -/
theorem aoo_radial_norm_le (h1 : ∀ u v, ‖u‖ < 1 / 3 → ‖Ω u v‖ ≤ a * ‖v‖) {u : AooX}
    (hu : ‖u‖ ≤ 1 / 4) : ‖∫ t in (0 : ℝ)..1, Ω ((t : ℂ) • u) u‖ ≤ a * ‖u‖ := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := a * ‖u‖) (f := fun t : ℝ ↦ Ω ((t : ℂ) • u) u) (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      refine h1 _ _ ?_
      rw [aoo_norm_real_smul, abs_of_pos ht.1]
      nlinarith [ht.2, ht.1, norm_nonneg u])
  simpa using h

omit [NormedSpace ℝ E] in
/-- The radial integrand `t ↦ Ω_{tu}(u)` of a form with base-point Lipschitz bound
`‖Ω_u(v) - Ω_{u'}(v)‖ ≤ b ‖u - u'‖ ‖v‖` on the ball `‖u‖ < 1/3` is interval integrable on
`[0, 1]` for `‖u‖ ≤ 1/4` (it is Lipschitz in `t`). -/
theorem aoo_radial_intervalIntegrable (hb : 0 ≤ b)
    (h3 : ∀ u u' v, ‖u‖ < 1 / 3 → ‖u'‖ < 1 / 3 → ‖Ω u v - Ω u' v‖ ≤ b * ‖u - u'‖ * ‖v‖)
    {u : AooX} (hu : ‖u‖ ≤ 1 / 4) :
    IntervalIntegrable (fun t : ℝ ↦ Ω ((t : ℂ) • u) u) MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  have hsm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) • u‖ < 1 / 3 := fun t ht ↦ by
    rw [aoo_norm_real_smul, abs_of_nonneg ht.1]
    nlinarith [ht.2, ht.1, norm_nonneg u]
  have hlip : LipschitzOnWith (Real.toNNReal (b * ‖u‖ * ‖u‖))
      (fun t : ℝ ↦ Ω ((t : ℂ) • u) u) (Set.Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
    rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity), Real.dist_eq]
    refine (h3 _ _ u (hsm t ht) (hsm s hs)).trans (le_of_eq ?_)
    have e : (t : ℂ) • u - (s : ℂ) • u = ((t - s : ℝ) : ℂ) • u := by
      rw [Complex.ofReal_sub]
      exact (sub_smul _ _ _).symm
    rw [e, aoo_norm_real_smul]
    ring
  exact hlip.continuousOn

/-- Lipschitz bound for the radial primitive of a form `Ω` that is bounded by `a ‖v‖`,
additive in `v` and base-point Lipschitz with constant `b ‖v‖` on the ball `‖u‖ < 1/3`:
`‖∫₀¹ Ω_{tu}(u) dt - ∫₀¹ Ω_{tv}(v) dt‖ ≤ (a + b/4) ‖u - v‖` for `‖u‖, ‖v‖ ≤ 1/4`. -/
theorem aoo_radial_sub_le (hb : 0 ≤ b) (h1 : ∀ u v, ‖u‖ < 1 / 3 → ‖Ω u v‖ ≤ a * ‖v‖)
    (h2 : ∀ u v v', ‖u‖ < 1 / 3 → Ω u v - Ω u v' = Ω u (v - v'))
    (h3 : ∀ u u' v, ‖u‖ < 1 / 3 → ‖u'‖ < 1 / 3 → ‖Ω u v - Ω u' v‖ ≤ b * ‖u - u'‖ * ‖v‖)
    {u v : AooX} (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖(∫ t in (0 : ℝ)..1, Ω ((t : ℂ) • u) u) - ∫ t in (0 : ℝ)..1, Ω ((t : ℂ) • v) v‖ ≤
      (a + b / 4) * ‖u - v‖ := by
  rw [← intervalIntegral.integral_sub (aoo_radial_intervalIntegrable hb h3 hu)
    (aoo_radial_intervalIntegrable hb h3 hv)]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := (a + b / 4) * ‖u - v‖)
    (f := fun t : ℝ ↦ Ω ((t : ℂ) • u) u - Ω ((t : ℂ) • v) v) (fun t ht ↦ by
      rw [Set.uIoc_of_le zero_le_one] at ht
      have htu : ‖(t : ℂ) • u‖ < 1 / 3 := by
        rw [aoo_norm_real_smul, abs_of_pos ht.1]
        nlinarith [ht.2, ht.1, norm_nonneg u]
      have htv : ‖(t : ℂ) • v‖ < 1 / 3 := by
        rw [aoo_norm_real_smul, abs_of_pos ht.1]
        nlinarith [ht.2, ht.1, norm_nonneg v]
      have e1 : Ω ((t : ℂ) • u) u - Ω ((t : ℂ) • v) v =
          Ω ((t : ℂ) • u) (u - v) + (Ω ((t : ℂ) • u) v - Ω ((t : ℂ) • v) v) := by
        rw [← h2 _ _ _ htu]
        abel
      have b1 := h1 ((t : ℂ) • u) (u - v) htu
      have b2 := h3 ((t : ℂ) • u) ((t : ℂ) • v) v htu htv
      have e2 : (t : ℂ) • u - (t : ℂ) • v = (t : ℂ) • (u - v) := (smul_sub _ _ _).symm
      rw [e2, aoo_norm_real_smul, abs_of_pos ht.1] at b2
      have h4 : t * ‖v‖ ≤ 1 / 4 := by nlinarith [ht.2, ht.1, norm_nonneg v]
      have b3 : b * (t * ‖u - v‖) * ‖v‖ ≤ b / 4 * ‖u - v‖ :=
        calc b * (t * ‖u - v‖) * ‖v‖ = b * ‖u - v‖ * (t * ‖v‖) := by ring
          _ ≤ b * ‖u - v‖ * (1 / 4) :=
              mul_le_mul_of_nonneg_left h4 (mul_nonneg hb (norm_nonneg _))
          _ = b / 4 * ‖u - v‖ := by ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith)
  simpa using h

end Radial

/-! ### The operator and the scalar -/

/-- **[S4] Invariant ball**: `‖R(u)‖ ≤ 1/4` for `‖u‖ ≤ 1/4`. -/
theorem aooR_maps_ball {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ ≤ 1 / 4) : ‖aooR w z u‖ ≤ 1 / 4 := by
  have hu3 : ‖u‖ < 1 / 3 := lt_of_le_of_lt hu (by norm_num)
  unfold aooR
  simp only [hu3, ↓reduceIte]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_aooSource_le hw0 hw1 hz
  have h2 := aoo_radial_norm_le (Ω := aooOmega w z) (a := 21 / 86)
    (fun u v hu ↦ norm_aooOmega_le hw0 hw1 hz hu v) hu
  linarith

/-- **[S4] Contraction**: `‖R(u) - R(v)‖ ≤ ‖u - v‖ / 2` on the closed ball of radius
`1/4`. -/
theorem aooR_lipschitz {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u v : AooX} (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖aooR w z u - aooR w z v‖ ≤ 1 / 2 * ‖u - v‖ := by
  have hu3 : ‖u‖ < 1 / 3 := lt_of_le_of_lt hu (by norm_num)
  have hv3 : ‖v‖ < 1 / 3 := lt_of_le_of_lt hv (by norm_num)
  unfold aooR
  simp only [hu3, hv3, ↓reduceIte]
  rw [add_sub_add_left_eq_sub]
  have h := aoo_radial_sub_le (Ω := aooOmega w z) (a := 21 / 86) (b := 336 / 473)
    (by norm_num) (fun u v hu ↦ norm_aooOmega_le hw0 hw1 hz hu v)
    (fun u v v' hu ↦ aooOmega_sub_right hw0 hw1 hz hu v v')
    (fun u u' v hu hu' ↦ norm_aooOmega_sub_left_le hw0 hw1 hz hu hu' v) hu hv
  refine h.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))

/-- **[S4] Scalar Lipschitz bound**: `|c(u) - c(v)| ≤ ‖u - v‖` on the closed ball of radius
`1/4`. -/
theorem aooC_lipschitz {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u v : AooX} (hu : ‖u‖ ≤ 1 / 4) (hv : ‖v‖ ≤ 1 / 4) :
    ‖aooC w z u - aooC w z v‖ ≤ ‖u - v‖ := by
  have hu3 : ‖u‖ < 1 / 3 := lt_of_le_of_lt hu (by norm_num)
  have hv3 : ‖v‖ < 1 / 3 := lt_of_le_of_lt hv (by norm_num)
  unfold aooC
  simp only [hu3, hv3, ↓reduceIte]
  rw [add_sub_add_left_eq_sub]
  have h := aoo_radial_sub_le (Ω := aooNu w z) (a := 21 / 43) (b := 672 / 473)
    (by norm_num) (fun u v hu ↦ norm_aooNu_le hw0 hw1 hz hu v)
    (fun u v v' hu ↦ aooNu_sub_right hw0 hw1 hz hu v v')
    (fun u u' v hu hu' ↦ norm_aooNu_sub_left_le hw0 hw1 hz hu hu' v) hu hv
  refine h.trans ?_
  have h0 := norm_nonneg (u - v)
  nlinarith

end Ising3D
