import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAC: Karamata's Tauberian theorem for power series

Generic real analysis used by `cubic_ising_onsager.tex`, l. 3987-3991 (proof of the moment
characterisation (field:spontaneous) of the spontaneous magnetisation, and the conditional
critical-isotherm remark). No Ising object occurs. Mathlib has no Tauberian theorem.

Main result, `exAC_karamata`: for `a n ≥ 0`, `ρ > 0` and `f(x) = ∑ a n x^n` on `(0, 1)`,
`(1 - x)^ρ f(x) → C` as `x → 1⁻` implies `n^(-ρ) ∑_{k ≤ n} a k → C / Γ(1 + ρ)`.

Proof (Karamata's polynomial method).
* Abelian side: for a polynomial `P`, the weighted series `∑ a n x^n P(x^n)` equals
  `∑_k P_k f(x^(k+1))` (`exAC_polySum`), and `(1 - x)^ρ` times it tends to `C Λ_ρ(P)` with
  `Λ_ρ(P) = ∑_k P_k (k+1)^(-ρ)` (`exAC_lam`, `exAC_polySum_tendsto`).
* Integral side: `Γ(ρ) Λ_ρ(P) = J_ρ(P) = ∫_0^∞ t^(ρ-1) e^(-t) P(e^(-t)) dt` (`exAC_J_poly`), a
  positive functional, and `J_ρ` of the step function `s ↦ 1/s` on `[e^(-τ), 1]` is `τ^ρ/ρ`
  (`exAC_J_step`).
* Sandwich: Weierstrass approximation of continuous functions squeezed between two step
  functions gives polynomials `Q ≤ step_{1/e} ≤ P` on `[0, 1]` with `Λ_ρ(P)`, `Λ_ρ(Q)` within
  `ε` of `1/Γ(1 + ρ)` (`exAC_lam_above`, `exAC_lam_below`).
* At `x = e^(-1/N)` the step weight cuts the series at degree `N` (`exAC_step_hasSum`), and
  `N (1 - e^(-1/N)) → 1`.
-/

set_option autoImplicit false

namespace Ising3D

open Filter Topology MeasureTheory Set

/-- The step function of Karamata's argument: `s ↦ 1/s` for `θ ≤ s`, and `0` below `θ`. -/
noncomputable def exAC_step (θ s : ℝ) : ℝ := if θ ≤ s then s⁻¹ else 0

/-- The moment functional `Λ_ρ(P) = ∑_k P_k (k + 1) ^ (-ρ)` on real polynomials. -/
noncomputable def exAC_lam (ρ : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * ((k : ℝ) + 1) ^ (-ρ)

/-- The weighted integral `J_ρ(h) = ∫_0^∞ t^(ρ-1) e^(-t) h(e^(-t)) dt`. -/
noncomputable def exAC_J (ρ : ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (ρ - 1) * Real.exp (-t) * h (Real.exp (-t))

/-- Integrability of `t^(ρ-1) e^(-r t)` on `(0, ∞)` for `ρ, r > 0`. -/
theorem exAC_integrableOn_weight (ρ r : ℝ) (hρ : 0 < ρ) (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-(r * t))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := ρ - 1) (b := r)
    (by linarith) one_pos hr
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_one, neg_mul]

/-- For a polynomial `P`, the integrand of `J_ρ(P)` is integrable and
`J_ρ(P) = Γ(ρ) Λ_ρ(P)`. -/
theorem exAC_J_poly (ρ : ℝ) (hρ : 0 < ρ) (P : Polynomial ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t))) (Ioi 0) ∧
      exAC_J ρ (fun s => P.eval s) = Real.Gamma ρ * exAC_lam ρ P := by
  have key : ∀ t : ℝ, t ^ (ρ - 1) * Real.exp (-t) * P.eval (Real.exp (-t)) =
      ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (t ^ (ρ - 1) * Real.exp (-(((k : ℝ) + 1) * t))) := by
    intro t
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have : Real.exp (-(((k : ℝ) + 1) * t)) = Real.exp (-t) * Real.exp (-t) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      ring_nf
    rw [this]
    ring
  have hint : ∀ k ∈ Finset.range (P.natDegree + 1), Integrable
      (fun t : ℝ => P.coeff k * (t ^ (ρ - 1) * Real.exp (-(((k : ℝ) + 1) * t))))
      (volume.restrict (Ioi 0)) := by
    intro k _
    exact (exAC_integrableOn_weight ρ ((k : ℝ) + 1) hρ (by positivity)).const_mul _
  constructor
  · have : IntegrableOn (fun t : ℝ => ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (t ^ (ρ - 1) * Real.exp (-(((k : ℝ) + 1) * t)))) (Ioi 0) :=
      integrable_finsetSum _ hint
    exact this.congr_fun (fun t _ => (key t).symm) measurableSet_Ioi
  · unfold exAC_J exAC_lam
    simp only [key]
    rw [integral_finsetSum _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hρ (by positivity)]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
    ring

/-- For `τ > 0` and a constant `κ`, the integrand of `J_ρ(step_{e^(-τ)} + κ)` is integrable and
`J_ρ(step_{e^(-τ)} + κ) = τ^ρ/ρ + κ Γ(ρ)`. -/
theorem exAC_J_step (ρ τ κ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ) :
    IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-t) *
        (exAC_step (Real.exp (-τ)) (Real.exp (-t)) + κ)) (Ioi 0) ∧
      exAC_J ρ (fun s => exAC_step (Real.exp (-τ)) s + κ) = τ ^ ρ / ρ + κ * Real.Gamma ρ := by
  have key : ∀ t : ℝ, t ^ (ρ - 1) * Real.exp (-t) *
      (exAC_step (Real.exp (-τ)) (Real.exp (-t)) + κ) =
      (Iic τ).indicator (fun t : ℝ => t ^ (ρ - 1)) t +
        κ * (Real.exp (-t) * t ^ (ρ - 1)) := by
    intro t
    unfold exAC_step
    by_cases ht : t ≤ τ
    · have h1 : Real.exp (-τ) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
      simp only [h1, ↓reduceIte]
      rw [ indicator_of_mem (show t ∈ Iic τ from ht)]
      have := (Real.exp_pos (-t)).ne'
      field_simp
    · have h1 : ¬ Real.exp (-τ) ≤ Real.exp (-t) := by
        rw [Real.exp_le_exp]; linarith
      simp only [h1, ↓reduceIte]
      rw [ indicator_of_notMem (show t ∉ Iic τ from ht)]
      ring
  have hpow : IntegrableOn (fun t : ℝ => t ^ (ρ - 1)) (Ioc 0 τ) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h1 : Integrable ((Iic τ).indicator (fun t : ℝ => t ^ (ρ - 1)))
      (volume.restrict (Ioi 0)) := by
    rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact hpow
  have h2 : Integrable (fun t : ℝ => κ * (Real.exp (-t) * t ^ (ρ - 1)))
      (volume.restrict (Ioi 0)) := (Real.GammaIntegral_convergent hρ).const_mul κ
  constructor
  · have h3 : IntegrableOn (fun t : ℝ => (Iic τ).indicator (fun t : ℝ => t ^ (ρ - 1)) t +
        κ * (Real.exp (-t) * t ^ (ρ - 1))) (Ioi 0) := h1.add h2
    exact h3.congr_fun (fun t _ => (key t).symm) measurableSet_Ioi
  · unfold exAC_J
    simp only [key]
    rw [integral_add h1 h2, integral_const_mul, ← Real.Gamma_eq_integral hρ,
      setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hτ.le, integral_rpow (Or.inl (by linarith))]
    rw [sub_add_cancel, Real.zero_rpow hρ.ne', sub_zero]

/-- Monotonicity of `J_ρ` in the function, for integrable integrands compared on `(0, 1)`. -/
theorem exAC_J_mono (ρ : ℝ) (h₁ h₂ : ℝ → ℝ)
    (i₁ : IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-t) * h₁ (Real.exp (-t))) (Ioi 0))
    (i₂ : IntegrableOn (fun t : ℝ => t ^ (ρ - 1) * Real.exp (-t) * h₂ (Real.exp (-t))) (Ioi 0))
    (hle : ∀ s ∈ Ioo (0 : ℝ) 1, h₁ s ≤ h₂ s) : exAC_J ρ h₁ ≤ exAC_J ρ h₂ := by
  refine setIntegral_mono_on i₁ i₂ measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  refine mul_le_mul_of_nonneg_left (hle _ ⟨Real.exp_pos _, ?_⟩) ?_
  · rw [Real.exp_lt_one_iff]; linarith
  · exact mul_nonneg (Real.rpow_nonneg ht0.le _) (Real.exp_pos _).le

/-- A continuous function between two step functions: for `0 < c < d` there is a continuous
`H` with `step_d ≤ H ≤ step_c` everywhere. -/
theorem exAC_step_sandwich (c d : ℝ) (hc : 0 < c) (hcd : c < d) :
    ∃ H : ℝ → ℝ, Continuous H ∧ ∀ s, exAC_step d s ≤ H s ∧ H s ≤ exAC_step c s := by
  have hdc : 0 < d - c := by linarith
  refine ⟨fun s => max 0 (min 1 ((s - c) / (d - c))) / max s c, ?_, fun s => ?_⟩
  · have h1 : Continuous fun s : ℝ => (s - c) / (d - c) :=
      (continuous_id.sub continuous_const).div_const _
    have h2 : Continuous fun s : ℝ => max 0 (min 1 ((s - c) / (d - c))) :=
      continuous_const.max (continuous_const.min h1)
    have h3 : Continuous fun s : ℝ => max s c := continuous_id.max continuous_const
    exact h2.div h3 (fun s => (lt_max_of_lt_right hc).ne')
  · unfold exAC_step
    rcases lt_or_ge s c with hsc | hsc
    · have h1 : ¬ d ≤ s := by linarith
      have h2 : ¬ c ≤ s := by linarith
      have h3 : (s - c) / (d - c) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hdc.le
      have h4 : max 0 (min 1 ((s - c) / (d - c))) = 0 :=
        max_eq_left ((min_le_right _ _).trans h3)
      simp only [h1, h2, ↓reduceIte, h4, zero_div, le_refl, and_self]
    · have hs0 : 0 < s := lt_of_lt_of_le hc hsc
      have hmax : max s c = s := max_eq_left hsc
      have hnum0 : 0 ≤ max 0 (min 1 ((s - c) / (d - c))) := le_max_left _ _
      have hnum1 : max 0 (min 1 ((s - c) / (d - c))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      simp only [hsc, ↓reduceIte, hmax]
      rcases lt_or_ge s d with hsd | hsd
      · have h1 : ¬ d ≤ s := by linarith
        simp only [h1, ↓reduceIte]
        refine ⟨div_nonneg hnum0 hs0.le, ?_⟩
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hnum1 hs0.le
      · have h5 : 1 ≤ (s - c) / (d - c) := by
          rw [le_div_iff₀ hdc]; linarith
        have h6 : max 0 (min 1 ((s - c) / (d - c))) = 1 := by
          rw [min_eq_left h5]; exact max_eq_right zero_le_one
        simp only [hsd, ↓reduceIte, h6, one_div, le_refl, and_self]

/-- Weierstrass approximation from above: for `0 < c < d` and `ε > 0` there is a polynomial
`P` with `step_d ≤ P ≤ step_c + ε` on `[0, 1]`. -/
theorem exAC_poly_above (c d ε : ℝ) (hc : 0 < c) (hcd : c < d) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      exAC_step d s ≤ P.eval s ∧ P.eval s ≤ exAC_step c s + ε := by
  obtain ⟨H, hH, hb⟩ := exAC_step_sandwich c d hc hcd
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 H hH.continuousOn (ε / 2)
    (by positivity)
  refine ⟨p + Polynomial.C (ε / 2), fun s hs => ?_⟩
  have h1 := abs_lt.mp (hp s hs)
  have h2 := hb s
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Weierstrass approximation from below: for `0 < c < d` and `ε > 0` there is a polynomial
`Q` with `step_d - ε ≤ Q ≤ step_c` on `[0, 1]`. -/
theorem exAC_poly_below (c d ε : ℝ) (hc : 0 < c) (hcd : c < d) (hε : 0 < ε) :
    ∃ Q : Polynomial ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      exAC_step d s - ε ≤ Q.eval s ∧ Q.eval s ≤ exAC_step c s := by
  obtain ⟨H, hH, hb⟩ := exAC_step_sandwich c d hc hcd
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 H hH.continuousOn (ε / 2)
    (by positivity)
  refine ⟨p - Polynomial.C (ε / 2), fun s hs => ?_⟩
  have h1 := abs_lt.mp (hp s hs)
  have h2 := hb s
  simp only [Polynomial.eval_sub, Polynomial.eval_C]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- A polynomial above the step function `step_{1/e}` on `[0, 1]` whose moment functional is
at most `1/Γ(1 + ρ) + ε`. -/
theorem exAC_lam_above (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ P : Polynomial ℝ, (∀ s ∈ Icc (0 : ℝ) 1, exAC_step (Real.exp (-1)) s ≤ P.eval s) ∧
      exAC_lam ρ P ≤ 1 / Real.Gamma (1 + ρ) + ε := by
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hG1 : Real.Gamma (1 + ρ) = ρ * Real.Gamma ρ := by
    rw [add_comm, Real.Gamma_add_one hρ.ne']
  set η : ℝ := ε / 2 * (ρ * Real.Gamma ρ) with hη
  have hη0 : 0 < η := by positivity
  -- choose `δ > 0` with `(1 + δ) ^ ρ < 1 + η`
  have hcont : ContinuousAt (fun τ : ℝ => τ ^ ρ) 1 :=
    Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη0
  have hτ : (1 + δ / 2) ^ ρ < 1 + η := by
    have h := hδ (x := 1 + δ / 2) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith)
    rw [Real.dist_eq, Real.one_rpow] at h
    linarith [(abs_lt.mp h).2]
  obtain ⟨P, hP⟩ := exAC_poly_above (Real.exp (-(1 + δ / 2))) (Real.exp (-1)) (ε / 2)
    (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  refine ⟨P, fun s hs => (hP s hs).1, ?_⟩
  have hJP := exAC_J_poly ρ hρ P
  have hJS := exAC_J_step ρ (1 + δ / 2) (ε / 2) hρ (by positivity)
  have hmono := exAC_J_mono ρ (fun s => P.eval s)
    (fun s => exAC_step (Real.exp (-(1 + δ / 2))) s + ε / 2) hJP.1 hJS.1
    (fun s hs => (hP s ⟨hs.1.le, hs.2.le⟩).2)
  rw [hJP.2, hJS.2] at hmono
  rw [hG1, div_add' _ _ _ (by positivity : ρ * Real.Gamma ρ ≠ 0), le_div_iff₀ (by positivity)]
  have h3 : (1 + δ / 2) ^ ρ / ρ ≤ (1 + η) / ρ := div_le_div_of_nonneg_right hτ.le hρ.le
  have h4 : (1 + η) / ρ * ρ = 1 + η := div_mul_cancel₀ _ hρ.ne'
  nlinarith [hmono, h3, h4, hG, hρ]

/-- A polynomial below the step function `step_{1/e}` on `[0, 1]` whose moment functional is
at least `1/Γ(1 + ρ) - ε`. -/
theorem exAC_lam_below (ρ ε : ℝ) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ Q : Polynomial ℝ, (∀ s ∈ Icc (0 : ℝ) 1, Q.eval s ≤ exAC_step (Real.exp (-1)) s) ∧
      1 / Real.Gamma (1 + ρ) - ε ≤ exAC_lam ρ Q := by
  have hG : 0 < Real.Gamma ρ := Real.Gamma_pos_of_pos hρ
  have hG1 : Real.Gamma (1 + ρ) = ρ * Real.Gamma ρ := by
    rw [add_comm, Real.Gamma_add_one hρ.ne']
  set η : ℝ := ε / 2 * (ρ * Real.Gamma ρ) with hη
  have hη0 : 0 < η := by positivity
  have hcont : ContinuousAt (fun τ : ℝ => τ ^ ρ) 1 :=
    Real.continuousAt_rpow_const 1 ρ (Or.inl one_ne_zero)
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp hcont η hη0
  set δ₁ : ℝ := min δ 1 / 2 with hδ₁
  have hδ₁0 : 0 < δ₁ := by positivity
  have hδ₁1 : δ₁ < 1 := by
    have : min δ 1 ≤ 1 := min_le_right _ _
    rw [hδ₁]; linarith
  have hδ₁δ : δ₁ < δ := by
    have : min δ 1 ≤ δ := min_le_left _ _
    rw [hδ₁]; linarith
  have hτ : 1 - η < (1 - δ₁) ^ ρ := by
    have h := hδ (x := 1 - δ₁) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ₁0]; exact hδ₁δ)
    rw [Real.dist_eq, Real.one_rpow] at h
    linarith [(abs_lt.mp h).1]
  obtain ⟨Q, hQ⟩ := exAC_poly_below (Real.exp (-1)) (Real.exp (-(1 - δ₁))) (ε / 2)
    (Real.exp_pos _) (Real.exp_lt_exp.mpr (by linarith)) (by positivity)
  refine ⟨Q, fun s hs => (hQ s hs).2, ?_⟩
  have hJQ := exAC_J_poly ρ hρ Q
  have hJS := exAC_J_step ρ (1 - δ₁) (-(ε / 2)) hρ (by linarith)
  have hmono := exAC_J_mono ρ (fun s => exAC_step (Real.exp (-(1 - δ₁))) s + -(ε / 2))
    (fun s => Q.eval s) hJS.1 hJQ.1
    (fun s hs => by
      have := (hQ s ⟨hs.1.le, hs.2.le⟩).1
      linarith)
  rw [hJQ.2, hJS.2] at hmono
  rw [hG1, div_sub' (by positivity : ρ * Real.Gamma ρ ≠ 0), div_le_iff₀ (by positivity)]
  have h3 : (1 - η) / ρ ≤ (1 - δ₁) ^ ρ / ρ := div_le_div_of_nonneg_right hτ.le hρ.le
  have h4 : (1 - η) / ρ * ρ = 1 - η := div_mul_cancel₀ _ hρ.ne'
  nlinarith [hmono, h3, h4, hG, hρ]

/-- Abelian limit for a monomial weight: if `(1 - x)^ρ f(x) → C` as `x → 1⁻`, then
`(1 - x)^ρ f(x^(k+1)) → C (k + 1)^(-ρ)`. -/
theorem exAC_abel_monomial (f : ℝ → ℝ) (ρ C : ℝ)
    (hlim : Tendsto (fun x => (1 - x) ^ ρ * f x) (𝓝[<] 1) (𝓝 C)) (k : ℕ) :
    Tendsto (fun x : ℝ => (1 - x) ^ ρ * f (x ^ (k + 1))) (𝓝[<] 1)
      (𝓝 (C * ((k : ℝ) + 1) ^ (-ρ))) := by
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hφ : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝 1) (𝓝 1) := by
        simpa using (continuous_pow (k + 1)).tendsto (1 : ℝ)
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero k)
  have h1 : Tendsto (fun x : ℝ => (1 - x ^ (k + 1)) ^ ρ * f (x ^ (k + 1))) (𝓝[<] 1) (𝓝 C) :=
    hlim.comp hφ
  have hG : Tendsto (fun x : ℝ => (∑ i ∈ Finset.range (k + 1), x ^ i) ^ (-ρ)) (𝓝[<] 1)
      (𝓝 (((k : ℝ) + 1) ^ (-ρ))) := by
    have hc : ContinuousAt (fun x : ℝ => (∑ i ∈ Finset.range (k + 1), x ^ i) ^ (-ρ)) 1 := by
      refine ContinuousAt.rpow_const ?_ (Or.inl ?_)
      · exact (continuous_finsetSum _ fun i _ => continuous_pow i).continuousAt
      · simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        positivity
    have h := hc.tendsto
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine (h1.mul hG).congr' ?_
  filter_upwards [hIoo] with x hx
  have hgeom : 1 - x ^ (k + 1) = (∑ i ∈ Finset.range (k + 1), x ^ i) * (1 - x) := by
    rw [mul_comm, mul_neg_geom_sum]
  have hGpos : 0 < ∑ i ∈ Finset.range (k + 1), x ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hx.1 i) Finset.nonempty_range_add_one
  have h1x : 0 ≤ 1 - x := by linarith [hx.2]
  rw [hgeom, Real.mul_rpow hGpos.le h1x, Real.rpow_neg hGpos.le]
  have := (Real.rpow_pos_of_pos hGpos ρ).ne'
  field_simp

/-- The value `∑_k P_k f(x^(k+1))` of the weighted series `∑_n a_n x^n P(x^n)`, where
`f(x) = ∑_n a_n x^n`. -/
noncomputable def exAC_polySum (f : ℝ → ℝ) (P : Polynomial ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * f (x ^ (k + 1))

/-- The weighted series `∑_n a_n x^n P(x^n)` converges to `exAC_polySum f P x` for
`0 < x < 1`. -/
theorem exAC_polySum_hasSum (a : ℕ → ℝ) (f : ℝ → ℝ)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x))
    (P : Polynomial ℝ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun n : ℕ => a n * x ^ n * P.eval (x ^ n)) (exAC_polySum f P x) := by
  unfold exAC_polySum
  have h : ∀ n : ℕ, a n * x ^ n * P.eval (x ^ n) =
      ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (a n * (x ^ (k + 1)) ^ n) := by
    intro n
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have : (x ^ (k + 1)) ^ n = (x ^ n) ^ k * x ^ n := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [this]
    ring
  simp only [h]
  refine hasSum_sum fun k _ => ?_
  exact (hf _ ⟨pow_pos hx.1 _, pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero k)⟩).mul_left _

/-- Abelian limit for a polynomial weight:
`(1 - x)^ρ ∑_n a_n x^n P(x^n) → C Λ_ρ(P)` as `x → 1⁻`. -/
theorem exAC_polySum_tendsto (f : ℝ → ℝ) (ρ C : ℝ)
    (hlim : Tendsto (fun x => (1 - x) ^ ρ * f x) (𝓝[<] 1) (𝓝 C)) (P : Polynomial ℝ) :
    Tendsto (fun x : ℝ => (1 - x) ^ ρ * exAC_polySum f P x) (𝓝[<] 1)
      (𝓝 (C * exAC_lam ρ P)) := by
  unfold exAC_polySum exAC_lam
  simp only [Finset.mul_sum]
  refine tendsto_finsetSum _ fun k _ => ?_
  have h := (exAC_abel_monomial f ρ C hlim k).const_mul (P.coeff k)
  have e1 : (fun x : ℝ => (1 - x) ^ ρ * (P.coeff k * f (x ^ (k + 1)))) =
      fun x : ℝ => P.coeff k * ((1 - x) ^ ρ * f (x ^ (k + 1))) := by
    funext x; ring
  have e2 : C * (P.coeff k * ((k : ℝ) + 1) ^ (-ρ)) = P.coeff k * (C * ((k : ℝ) + 1) ^ (-ρ)) := by
    ring
  rw [e1, e2]
  exact h

/-- At `x = e^(-1/N)` the step weight cuts the series at degree `N`:
`∑_n a_n x^n step_{1/e}(x^n) = ∑_{n ≤ N} a_n`. -/
theorem exAC_step_hasSum (a : ℕ → ℝ) (N : ℕ) (hN : 0 < N) :
    HasSum (fun n : ℕ => a n * Real.exp (-(N : ℝ)⁻¹) ^ n *
        exAC_step (Real.exp (-1)) (Real.exp (-(N : ℝ)⁻¹) ^ n))
      (∑ n ∈ Finset.range (N + 1), a n) := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hpow : ∀ n : ℕ, Real.exp (-(N : ℝ)⁻¹) ^ n = Real.exp (-((n : ℝ) / N)) := by
    intro n
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  have hterm : ∀ n : ℕ, a n * Real.exp (-(N : ℝ)⁻¹) ^ n *
      exAC_step (Real.exp (-1)) (Real.exp (-(N : ℝ)⁻¹) ^ n) = if n ≤ N then a n else 0 := by
    intro n
    rw [hpow, exAC_step]
    by_cases hn : n ≤ N
    · have h1 : Real.exp (-1) ≤ Real.exp (-((n : ℝ) / N)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, div_le_one hN0]
        exact_mod_cast hn
      simp only [h1, hn, ↓reduceIte]
      have := (Real.exp_pos (-((n : ℝ) / N))).ne'
      field_simp
    · have h1 : ¬ Real.exp (-1) ≤ Real.exp (-((n : ℝ) / N)) := by
        rw [Real.exp_le_exp, neg_le_neg_iff, div_le_one hN0]
        exact_mod_cast hn
      simp only [h1, hn, ↓reduceIte, mul_zero]
  simp only [hterm]
  have h : HasSum (fun n : ℕ => if n ≤ N then a n else 0)
      (∑ n ∈ Finset.range (N + 1), if n ≤ N then a n else 0) :=
    hasSum_sum_of_ne_finset_zero (fun n hn => by
      have h2 : ¬ n ≤ N := by
        simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
      simp only [h2, ↓reduceIte])
  have e : ∑ n ∈ Finset.range (N + 1), (if n ≤ N then a n else 0) =
      ∑ n ∈ Finset.range (N + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have h2 : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    simp only [h2, ↓reduceIte]
  rw [← e]
  exact h

/-- The point `e^(-1/N)` lies in `(0, 1)` for `N ≥ 1`. -/
theorem exAC_exp_mem_Ioo (N : ℕ) (hN : 0 < N) : Real.exp (-(N : ℝ)⁻¹) ∈ Ioo (0 : ℝ) 1 := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff, neg_lt_zero]
  positivity

/-- If a polynomial dominates the step function on `[0, 1]`, the partial sums of a nonnegative
sequence are dominated by the weighted series at `x = e^(-1/N)`. -/
theorem exAC_partial_le_polySum (a : ℕ → ℝ) (f : ℝ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x))
    (P : Polynomial ℝ) (hP : ∀ s ∈ Icc (0 : ℝ) 1, exAC_step (Real.exp (-1)) s ≤ P.eval s)
    (N : ℕ) (hN : 0 < N) :
    ∑ n ∈ Finset.range (N + 1), a n ≤ exAC_polySum f P (Real.exp (-(N : ℝ)⁻¹)) := by
  have hx := exAC_exp_mem_Ioo N hN
  refine hasSum_le (fun n => ?_) (exAC_step_hasSum a N hN) (exAC_polySum_hasSum a f hf P _ hx)
  exact mul_le_mul_of_nonneg_left
    (hP _ ⟨pow_nonneg hx.1.le n, pow_le_one₀ hx.1.le hx.2.le⟩)
    (mul_nonneg (ha n) (pow_nonneg hx.1.le n))

/-- If a polynomial is dominated by the step function on `[0, 1]`, the weighted series at
`x = e^(-1/N)` is dominated by the partial sums of a nonnegative sequence. -/
theorem exAC_polySum_le_partial (a : ℕ → ℝ) (f : ℝ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x))
    (Q : Polynomial ℝ) (hQ : ∀ s ∈ Icc (0 : ℝ) 1, Q.eval s ≤ exAC_step (Real.exp (-1)) s)
    (N : ℕ) (hN : 0 < N) :
    exAC_polySum f Q (Real.exp (-(N : ℝ)⁻¹)) ≤ ∑ n ∈ Finset.range (N + 1), a n := by
  have hx := exAC_exp_mem_Ioo N hN
  refine hasSum_le (fun n => ?_) (exAC_polySum_hasSum a f hf Q _ hx) (exAC_step_hasSum a N hN)
  exact mul_le_mul_of_nonneg_left
    (hQ _ ⟨pow_nonneg hx.1.le n, pow_le_one₀ hx.1.le hx.2.le⟩)
    (mul_nonneg (ha n) (pow_nonneg hx.1.le n))

/-- `e^(-1/N) → 1` from below as `N → ∞`. -/
theorem exAC_exp_tendsto :
    Tendsto (fun N : ℕ => Real.exp (-(N : ℝ)⁻¹)) atTop (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun N : ℕ => -(N : ℝ)⁻¹) atTop (𝓝 (-0)) :=
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).neg
    rw [neg_zero] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2
  · filter_upwards [eventually_gt_atTop 0] with N hN
    exact (exAC_exp_mem_Ioo N hN).2

/-- `N (1 - e^(-1/N)) → 1`, hence its power `-ρ` tends to `1`. -/
theorem exAC_scale_tendsto (ρ : ℝ) :
    Tendsto (fun N : ℕ => ((N : ℝ) * (1 - Real.exp (-(N : ℝ)⁻¹))) ^ (-ρ)) atTop (𝓝 1) := by
  have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)
  have ht : Tendsto (fun N : ℕ => -(N : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun N : ℕ => -(N : ℝ)⁻¹) atTop (𝓝 (-0)) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).neg
      rwa [neg_zero] at h
    · filter_upwards [eventually_gt_atTop 0] with N hN
      have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      simp only [mem_compl_iff, mem_singleton_iff, neg_eq_zero, inv_eq_zero]
      exact hN0.ne'
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * (1 - Real.exp (-(N : ℝ)⁻¹))) atTop (𝓝 1) := by
    have h := hd.comp ht
    rw [Real.exp_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    simp only [Function.comp_apply, zero_add, smul_eq_mul, inv_neg, inv_inv]
    ring
  have h2 := h1.rpow_const (p := -ρ) (Or.inl one_ne_zero)
  rwa [Real.one_rpow] at h2

/-- The factorisation `N^(-ρ) = (N (1 - e^(-1/N)))^(-ρ) (1 - e^(-1/N))^ρ` for `N ≥ 1`. -/
theorem exAC_scale_eq (ρ : ℝ) (N : ℕ) (hN : 0 < N) :
    (N : ℝ) ^ (-ρ) = ((N : ℝ) * (1 - Real.exp (-(N : ℝ)⁻¹))) ^ (-ρ) *
      (1 - Real.exp (-(N : ℝ)⁻¹)) ^ ρ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx : 0 < 1 - Real.exp (-(N : ℝ)⁻¹) := by linarith [(exAC_exp_mem_Ioo N hN).2]
  rw [Real.mul_rpow hN0.le hx.le, Real.rpow_neg hx.le, mul_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos hx ρ).ne', mul_one]

/-- **Karamata's Tauberian theorem for power series** (Bingham-Goldie-Teugels, Sec. 1.7,
Corollary 1.7.3 with constant slowly varying part; used at `cubic_ising_onsager.tex`,
l. 3987). Let `a n ≥ 0`, let `f(x) = ∑ a n x^n` for `0 < x < 1`, and let `ρ > 0`. If
`(1 - x)^ρ f(x) → C` as `x → 1⁻`, then `n^(-ρ) ∑_{k ≤ n} a k → C / Γ(1 + ρ)`.
The limit `C` is automatically nonnegative, and `C = 0` is allowed. -/
theorem exAC_karamata (a : ℕ → ℝ) (f : ℝ → ℝ) (ρ C : ℝ) (ha : ∀ n, 0 ≤ a n) (hρ : 0 < ρ)
    (hf : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n : ℕ => a n * x ^ n) (f x))
    (hlim : Tendsto (fun x => (1 - x) ^ ρ * f x) (𝓝[<] 1) (𝓝 C)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (-ρ) * ∑ k ∈ Finset.range (n + 1), a k) atTop
      (𝓝 (C / Real.Gamma (1 + ρ))) := by
  have hC : 0 ≤ C := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) _)
      ((hf x hx).nonneg fun n => mul_nonneg (ha n) (pow_nonneg hx.1.le n))
  have hcomp : ∀ P : Polynomial ℝ, Tendsto (fun N : ℕ =>
      ((N : ℝ) * (1 - Real.exp (-(N : ℝ)⁻¹))) ^ (-ρ) *
        ((1 - Real.exp (-(N : ℝ)⁻¹)) ^ ρ * exAC_polySum f P (Real.exp (-(N : ℝ)⁻¹))))
      atTop (𝓝 (C * exAC_lam ρ P)) := by
    intro P
    have h := (exAC_scale_tendsto ρ).mul
      ((exAC_polySum_tendsto f ρ C hlim P).comp exAC_exp_tendsto)
    rw [one_mul] at h
    exact h
  have hscale : ∀ N : ℕ, 0 < N → 0 ≤ (N : ℝ) ^ (-ρ) := fun N _ =>
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [tendsto_order]
  constructor
  · intro b hb
    set ε : ℝ := (C / Real.Gamma (1 + ρ) - b) / (2 * (C + 1)) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    obtain ⟨Q, hQ, hlamQ⟩ := exAC_lam_below ρ ε hρ hε0
    have hCε : C * ε ≤ (C / Real.Gamma (1 + ρ) - b) / 2 := by
      rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hC, hb]
    have h1 : b < C * exAC_lam ρ Q := by
      have h2 : C * (1 / Real.Gamma (1 + ρ) - ε) ≤ C * exAC_lam ρ Q :=
        mul_le_mul_of_nonneg_left hlamQ hC
      have h3 : C * (1 / Real.Gamma (1 + ρ) - ε) = C / Real.Gamma (1 + ρ) - C * ε := by ring
      linarith
    filter_upwards [(tendsto_order.1 (hcomp Q)).1 b h1, eventually_gt_atTop 0] with N hN hN0
    refine lt_of_lt_of_le hN ?_
    rw [exAC_scale_eq ρ N hN0, mul_assoc]
    have hx := exAC_exp_mem_Ioo N hN0
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exAC_polySum_le_partial a f ha hf Q hQ N hN0) (Real.rpow_nonneg (by linarith [hx.2]) _))
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith [hx.2])) _)
  · intro b hb
    set ε : ℝ := (b - C / Real.Gamma (1 + ρ)) / (2 * (C + 1)) with hε
    have hε0 : 0 < ε := div_pos (by linarith) (by linarith)
    obtain ⟨P, hP, hlamP⟩ := exAC_lam_above ρ ε hρ hε0
    have hCε : C * ε ≤ (b - C / Real.Gamma (1 + ρ)) / 2 := by
      rw [hε, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [hC, hb]
    have h1 : C * exAC_lam ρ P < b := by
      have h2 : C * exAC_lam ρ P ≤ C * (1 / Real.Gamma (1 + ρ) + ε) :=
        mul_le_mul_of_nonneg_left hlamP hC
      have h3 : C * (1 / Real.Gamma (1 + ρ) + ε) = C / Real.Gamma (1 + ρ) + C * ε := by ring
      linarith
    filter_upwards [(tendsto_order.1 (hcomp P)).2 b h1, eventually_gt_atTop 0] with N hN hN0
    refine lt_of_le_of_lt ?_ hN
    rw [exAC_scale_eq ρ N hN0, mul_assoc]
    have hx := exAC_exp_mem_Ioo N hN0
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (exAC_partial_le_polySum a f ha hf P hP N hN0) (Real.rpow_nonneg (by linarith [hx.2]) _))
      (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg N) (by linarith [hx.2])) _)

end Ising3D
