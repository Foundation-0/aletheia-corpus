import Ising.PaperII.Pressure.Analyticity.Series

/-!
# Paper II, stage P2M: the modified ratio has no `1/r` correction

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix D
(`appendices/D-critical-temperature.tex`) l.21-39, audit entry D.03. For a sequence `c_r` let
`ℓ_r = log(c_{r-2}²/(c_r c_{r-4}))`, `s_r = (ℓ_r⁻¹ + ℓ_{r-1}⁻¹)/2`; the modified ratio approximant
(eq:modified-ratio) is the product of
`F_r = (c_{r-2} c_{r-3}/(c_r c_{r-1}))^{1/4}` (`p2M_ratioRoot`) and
`E_r = exp[(s_r + s_{r-2})/(2 s_r (s_r - s_{r-2}))]` (`p2M_ratioExp`).

"For coefficients proportional to `τ_c^{-r} r^{γ-1}`, `γ ≠ 1`, the two factors carry opposite
relative corrections `∓(γ-1)/r`. Their product eliminates the leading correction without an input
value of `γ`." `p2M_modified_ratio`: for `c_r = A τ^{-r} r^{γ-1}` with `A ≠ 0`, `τ > 0`, `γ ≠ 1`,
as `r → ∞`,

`F_r = τ (1 - (γ-1)/r + O(r⁻²))`, `E_r = 1 + (γ-1)/r + O(r⁻²)`, `F_r E_r = τ (1 + O(r⁻²))`.

Proof: with `x = 1/r` the two factors are functions of `x` which are analytic at `x = 0`
(`p2M_ratioG1`, `p2M_ratioG2`); their values and first derivatives at `0` give the expansion. The
second logarithmic difference `ℓ_r` is `(γ-1) x² λ(x)` with `λ(0) = 4`, so `s_r` grows like
`r²/(4(γ-1))` and `s_r - s_{r-2}` like `r/(γ-1)`.

No numerical value of a critical parameter is used; `τ` and `γ` are symbols.
-/

open Filter Topology Asymptotics

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- `ℓ_r = log(c_{r-2}²/(c_r c_{r-4}))` (appendix D, l.25). -/
def p2M_ell (c : ℕ → ℝ) (r : ℕ) : ℝ := Real.log (c (r - 2) ^ 2 / (c r * c (r - 4)))

/-- `s_r = (ℓ_r⁻¹ + ℓ_{r-1}⁻¹)/2` (appendix D, l.26). -/
def p2M_sr (c : ℕ → ℝ) (r : ℕ) : ℝ := ((p2M_ell c r)⁻¹ + (p2M_ell c (r - 1))⁻¹) / 2

/-- The first factor of (eq:modified-ratio): the positive fourth root of
`c_{r-2} c_{r-3}/(c_r c_{r-1})`. -/
def p2M_ratioRoot (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  (c (r - 2) * c (r - 3) / (c r * c (r - 1))) ^ (1 / 4 : ℝ)

/-- The second factor of (eq:modified-ratio),
`exp[(s_r + s_{r-2})/(2 s_r (s_r - s_{r-2}))]`. -/
def p2M_ratioExp (c : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.exp ((p2M_sr c r + p2M_sr c (r - 2)) /
    (2 * p2M_sr c r * (p2M_sr c r - p2M_sr c (r - 2))))

/-- `κ(z) = log(1 + z)/z`, continued by `κ(0) = 1`. -/
def p2M_kappa : ℝ → ℝ := dslope (fun z : ℝ ↦ Real.log (1 + z)) 0

/-- `λ(x)` with `log((1 - 2x)²/(1 - 4x)) = x² λ(x)`, `λ(0) = 4`. -/
def p2M_lambda (x : ℝ) : ℝ := 4 / (1 - 4 * x) * p2M_kappa (4 * x ^ 2 / (1 - 4 * x))

/-- `σ(x)` with `s_r = σ(x)/((γ-1) x²)`, `x = 1/r`, for the model sequence. -/
def p2M_sigma (x : ℝ) : ℝ :=
  ((p2M_lambda x)⁻¹ + (1 - x) ^ 2 * (p2M_lambda (x / (1 - x)))⁻¹) / 2

/-- `T(x) = (1 - 2x)² σ(x/(1 - 2x))`, so that `s_{r-2} = T(x)/((γ-1) x²)`. -/
def p2M_sigmaT (x : ℝ) : ℝ := (1 - 2 * x) ^ 2 * p2M_sigma (x / (1 - 2 * x))

/-- `δ(x) = (σ(x) - T(x))/x`, continued to `x = 0`. -/
def p2M_ratioDelta : ℝ → ℝ := dslope (fun x ↦ p2M_sigma x - p2M_sigmaT x) 0

/-- The first factor divided by `τ` as a function of `x = 1/r`. -/
def p2M_ratioG1 (g x : ℝ) : ℝ :=
  Real.exp (g / 4 * (Real.log (1 - 2 * x) + Real.log (1 - 3 * x) - Real.log (1 - x)))

/-- The second factor as a function of `x = 1/r`. -/
def p2M_ratioG2 (g x : ℝ) : ℝ :=
  Real.exp (g * x * ((p2M_sigma x + p2M_sigmaT x) / (2 * p2M_sigma x * p2M_ratioDelta x)))

end

/-! ### Analytic functions at `0` -/

/-- The difference quotient `dslope f 0` is analytic at `0` if `f` is. -/
theorem p2M_analyticAt_dslope (f : ℝ → ℝ) (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p, hp⟩ := hf
  exact hp.dslope_fslope.analyticAt

/-- First order Taylor expansion of an analytic function: `G(x) = G(0) + G'(0) x + O(x²)`. -/
theorem p2M_taylor_one (G : ℝ → ℝ) (a b : ℝ) (hG : AnalyticAt ℝ G 0) (h0 : G 0 = a)
    (h1 : HasDerivAt G b 0) : (fun x ↦ G x - (a + b * x)) =O[𝓝 0] fun x ↦ x ^ 2 := by
  have hp := hG.hasFPowerSeriesAt
  have h := hp.isBigO_sub_partialSum_pow 2
  simp only [zero_add] at h
  refine (h.congr_left fun x ↦ ?_).trans (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_))
  · rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, pow_zero, pow_one, smul_eq_mul,
      iteratedDeriv_zero, iteratedDeriv_one, h0, h1.deriv]
    norm_num
  · simp

/-- `κ` is analytic at `0`, `κ(0) = 1` and `log(1 + z) = z κ(z)`. -/
theorem p2M_kappa_spec : AnalyticAt ℝ p2M_kappa 0 ∧ p2M_kappa 0 = 1 ∧
    ∀ z : ℝ, Real.log (1 + z) = z * p2M_kappa z := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) 1 0 := by
    have h2 := ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    simpa using h2
  refine ⟨p2M_analyticAt_dslope _ ?_, ?_, fun z ↦ ?_⟩
  · have h2 : AnalyticAt ℝ (fun z : ℝ ↦ 1 + z) 0 := by fun_prop
    exact h2.log (by norm_num)
  · rw [p2M_kappa, dslope_same, h1.deriv]
  · have h2 := sub_smul_dslope (fun z : ℝ ↦ Real.log (1 + z)) 0 z
    simp only [sub_zero, smul_eq_mul, add_zero, Real.log_one] at h2
    exact h2.symm

/-- `x/(1 - a x)` is analytic at `0`, vanishes there and has derivative `1`. -/
theorem p2M_shift_spec (a : ℝ) : AnalyticAt ℝ (fun x : ℝ ↦ x / (1 - a * x)) 0 ∧
    HasDerivAt (fun x : ℝ ↦ x / (1 - a * x)) 1 0 := by
  have h0 : (1 : ℝ) - a * 0 ≠ 0 := by norm_num
  constructor
  · refine AnalyticAt.fun_div (by fun_prop) (by fun_prop) h0
  · have h1 : HasDerivAt (fun x : ℝ ↦ 1 - a * x) (-a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub 1
    refine ((hasDerivAt_id (0 : ℝ)).fun_div h1 h0).congr_deriv ?_
    simp

/-- `λ` is analytic at `0` and `λ(0) = 4`. -/
theorem p2M_lambda_spec : AnalyticAt ℝ p2M_lambda 0 ∧ p2M_lambda 0 = 4 := by
  have h0 : (1 : ℝ) - 4 * 0 ≠ 0 := by norm_num
  constructor
  · have h1 : AnalyticAt ℝ (fun x : ℝ ↦ 4 * x ^ 2 / (1 - 4 * x)) 0 :=
      AnalyticAt.fun_div (by fun_prop) (by fun_prop) h0
    have h3 : AnalyticAt ℝ (fun x : ℝ ↦ 4 / (1 - 4 * x)) 0 :=
      AnalyticAt.fun_div (by fun_prop) (by fun_prop) h0
    exact h3.fun_mul (p2M_analyticAt_comp p2M_kappa _ 0 0 p2M_kappa_spec.1 h1 (by norm_num))
  · rw [p2M_lambda]
    norm_num
    exact p2M_kappa_spec.2.1

/-- `σ` is analytic at `0` and `σ(0) = 1/4`. -/
theorem p2M_sigma_spec : AnalyticAt ℝ p2M_sigma 0 ∧ p2M_sigma 0 = 1 / 4 := by
  obtain ⟨h1, h2⟩ := p2M_lambda_spec
  have h3 := (p2M_shift_spec 1).1
  simp only [one_mul] at h3
  have h5 : AnalyticAt ℝ (fun x : ℝ ↦ p2M_lambda (x / (1 - x))) 0 :=
    p2M_analyticAt_comp p2M_lambda _ 0 0 h1 h3 (zero_div _)
  constructor
  · refine AnalyticAt.fun_div (AnalyticAt.fun_add (h1.fun_inv (by rw [h2]; norm_num))
      (AnalyticAt.fun_mul (by fun_prop) (h5.fun_inv ?_))) analyticAt_const two_ne_zero
    simp [h2]
  · rw [p2M_sigma]
    simp only [sub_zero, div_one, one_pow, one_mul, h2]
    norm_num

/-- `T` is analytic at `0`, `T(0) = 1/4`, and `T'(0) = σ'(0) - 1`. -/
theorem p2M_sigmaT_spec : AnalyticAt ℝ p2M_sigmaT 0 ∧ p2M_sigmaT 0 = 1 / 4 ∧
    HasDerivAt p2M_sigmaT (deriv p2M_sigma 0 - 1) 0 := by
  obtain ⟨h1, h2⟩ := p2M_sigma_spec
  obtain ⟨h3, h4⟩ := p2M_shift_spec 2
  have h6 : AnalyticAt ℝ (fun x : ℝ ↦ p2M_sigma (x / (1 - 2 * x))) 0 :=
    p2M_analyticAt_comp p2M_sigma _ 0 0 h1 h3 (zero_div _)
  refine ⟨AnalyticAt.fun_mul (by fun_prop) h6, ?_, ?_⟩
  · rw [p2M_sigmaT]
    simp [h2]
  · have h8 : HasDerivAt (fun x : ℝ ↦ p2M_sigma (x / (1 - 2 * x))) (deriv p2M_sigma 0 * 1) 0 :=
      p2M_hasDerivAt_comp p2M_sigma _ _ _ 0 0 h1.differentiableAt.hasDerivAt h4 (zero_div _)
    have h9 : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) ^ 2) (-4) 0 := by
      have h10 := (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1).fun_pow 2
      refine h10.congr_deriv ?_
      norm_num
    refine (h9.fun_mul h8).congr_deriv ?_
    simp only [mul_zero, sub_zero, div_one, h2]
    norm_num
    ring

/-- `δ` is analytic at `0`, `δ(0) = 1` and `σ(x) - T(x) = x δ(x)`. -/
theorem p2M_ratioDelta_spec : AnalyticAt ℝ p2M_ratioDelta 0 ∧ p2M_ratioDelta 0 = 1 ∧
    ∀ x : ℝ, p2M_sigma x - p2M_sigmaT x = x * p2M_ratioDelta x := by
  obtain ⟨h1, h2⟩ := p2M_sigma_spec
  obtain ⟨h3, h4, h5⟩ := p2M_sigmaT_spec
  refine ⟨p2M_analyticAt_dslope _ (h1.fun_sub h3), ?_, fun x ↦ ?_⟩
  · rw [p2M_ratioDelta, dslope_same, (h1.differentiableAt.hasDerivAt.fun_sub h5).deriv]
    ring
  · have h6 := sub_smul_dslope (fun x ↦ p2M_sigma x - p2M_sigmaT x) 0 x
    simp only [sub_zero, smul_eq_mul, h2, h4, sub_self] at h6
    exact h6.symm

/-- The first factor as a function of `x = 1/r`: `G₁(x) = 1 - g x + O(x²)`. -/
theorem p2M_ratioG1_spec (g : ℝ) : AnalyticAt ℝ (p2M_ratioG1 g) 0 ∧ p2M_ratioG1 g 0 = 1 ∧
    HasDerivAt (p2M_ratioG1 g) (-g) 0 := by
  have hl : ∀ a : ℝ, AnalyticAt ℝ (fun x : ℝ ↦ Real.log (1 - a * x)) 0 ∧
      HasDerivAt (fun x : ℝ ↦ Real.log (1 - a * x)) (-a) 0 := by
    intro a
    constructor
    · have h1 : AnalyticAt ℝ (fun x : ℝ ↦ 1 - a * x) 0 := by fun_prop
      exact h1.log (by norm_num)
    · have h1 : HasDerivAt (fun x : ℝ ↦ 1 - a * x) (-a) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_sub 1
      refine (h1.log (by norm_num)).congr_deriv ?_
      norm_num
  have h1 := hl 1
  simp only [one_mul] at h1
  have h2 := ((hl 2).1.fun_add (hl 3).1).fun_sub h1.1
  have h3 := ((hl 2).2.fun_add (hl 3).2).fun_sub h1.2
  refine ⟨(analyticAt_const.fun_mul h2).rexp, ?_, ?_⟩
  · simp [p2M_ratioG1]
  · refine ((h3.const_mul (g / 4)).exp).congr_deriv ?_
    norm_num

/-- The second factor as a function of `x = 1/r`: `G₂(x) = 1 + g x + O(x²)`. -/
theorem p2M_ratioG2_spec (g : ℝ) : AnalyticAt ℝ (p2M_ratioG2 g) 0 ∧ p2M_ratioG2 g 0 = 1 ∧
    HasDerivAt (p2M_ratioG2 g) g 0 := by
  obtain ⟨h1, h2⟩ := p2M_sigma_spec
  obtain ⟨h3, h4, -⟩ := p2M_sigmaT_spec
  obtain ⟨h5, h6, -⟩ := p2M_ratioDelta_spec
  have h7 : AnalyticAt ℝ (fun x ↦ (p2M_sigma x + p2M_sigmaT x) /
      (2 * p2M_sigma x * p2M_ratioDelta x)) 0 := by
    refine (h1.fun_add h3).fun_div ((analyticAt_const.fun_mul h1).fun_mul h5) ?_
    rw [h2, h6]
    norm_num
  have h8 : (p2M_sigma 0 + p2M_sigmaT 0) / (2 * p2M_sigma 0 * p2M_ratioDelta 0) = 1 := by
    rw [h2, h4, h6]
    norm_num
  have h9 : AnalyticAt ℝ (fun x : ℝ ↦ g * x) 0 := by fun_prop
  refine ⟨(h9.fun_mul h7).rexp, ?_, ?_⟩
  · simp [p2M_ratioG2]
  · have h10 : HasDerivAt (fun x : ℝ ↦ g * x) g 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul g
    refine ((h10.fun_mul h7.differentiableAt.hasDerivAt).exp).congr_deriv ?_
    rw [h8]
    simp

/-! ### The model sequence -/

/-- `(a^g)²/(b^g c^g) = (a²/(b c))^g` for positive `a, b, c`. -/
theorem p2M_rpow_ratio (g a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a ^ g) ^ 2 / (b ^ g * c ^ g) = (a ^ 2 / (b * c)) ^ g := by
  rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hb.le hc.le,
    Real.rpow_pow_comm ha.le]

/-- `ℓ_r` for the model sequence: `ℓ_r = g x² λ(x)`, `x = 1/r`, `r ≥ 5`. -/
theorem p2M_ell_model (c : ℕ → ℝ) (A τ g : ℝ) (hA : A ≠ 0) (hτ : 0 < τ)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = A * (τ ^ r)⁻¹ * (r : ℝ) ^ g) (r : ℕ) (hr : 5 ≤ r) :
    p2M_ell c r = g * ((1 / (r : ℝ)) ^ 2 * p2M_lambda (1 / (r : ℝ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 4 := ⟨r - 4, by omega⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hm4 : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1 : c (m + 4 - 2) ^ 2 / (c (m + 4) * c (m + 4 - 4)) =
      (((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 4 : ℕ) : ℝ) * (m : ℝ))) ^ g := by
    rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega, hc (m + 2) (by omega),
      hc (m + 4) (by omega), hc m (by omega), ← p2M_rpow_ratio g _ _ _ hm2 hm4 hm]
    have e1 : ((m + 4 : ℕ) : ℝ) ^ g ≠ 0 := (Real.rpow_pos_of_pos hm4 g).ne'
    have e2 : (m : ℝ) ^ g ≠ 0 := (Real.rpow_pos_of_pos hm g).ne'
    have e3 : τ ≠ 0 := hτ.ne'
    generalize ((m + 4 : ℕ) : ℝ) ^ g = u at *
    generalize (m : ℝ) ^ g = v at *
    generalize ((m + 2 : ℕ) : ℝ) ^ g = w at *
    rw [show τ ^ (m + 4) = τ ^ m * τ ^ 4 by ring, show τ ^ (m + 2) = τ ^ m * τ ^ 2 by ring]
    field_simp
  have h2 : ((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 4 : ℕ) : ℝ) * (m : ℝ)) =
      1 + 4 * (1 / ((m + 4 : ℕ) : ℝ)) ^ 2 / (1 - 4 * (1 / ((m + 4 : ℕ) : ℝ))) := by
    have e1 : 1 - 4 * (1 / ((m + 4 : ℕ) : ℝ)) = m / ((m + 4 : ℕ) : ℝ) := by
      rw [eq_div_iff hm4.ne', sub_mul, mul_assoc, one_div_mul_cancel hm4.ne']
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  rw [p2M_ell, h1, Real.log_rpow (by positivity), h2, p2M_kappa_spec.2.2, p2M_lambda]
  ring

/-- `s_r` for the model sequence: `s_r = σ(x)/(g x²)`, `x = 1/r`, `r ≥ 6`. -/
theorem p2M_sr_model (c : ℕ → ℝ) (A τ g : ℝ) (hA : A ≠ 0) (hτ : 0 < τ)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = A * (τ ^ r)⁻¹ * (r : ℝ) ^ g) (r : ℕ) (hr : 6 ≤ r) :
    p2M_sr c r = p2M_sigma (1 / (r : ℝ)) / (g * (1 / (r : ℝ)) ^ 2) := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hx : 1 / ((r - 1 : ℕ) : ℝ) = 1 / (r : ℝ) / (1 - 1 / (r : ℝ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have h0 : (1 / (r : ℝ)) ≠ 0 := by positivity
  have h1 : 1 - 1 / (r : ℝ) ≠ 0 := by
    have : 1 / (r : ℝ) < 1 := by rwa [div_lt_one hr0]
    linarith
  rw [p2M_sr, p2M_ell_model c A τ g hA hτ hc r (by omega),
    p2M_ell_model c A τ g hA hτ hc (r - 1) (by omega), hx, p2M_sigma]
  generalize (1 / (r : ℝ)) = x at h0 h1 ⊢
  rw [mul_inv, mul_inv, mul_inv, mul_inv, div_eq_mul_inv _ (g * x ^ 2), mul_inv]
  generalize (p2M_lambda x)⁻¹ = a
  generalize (p2M_lambda (x / (1 - x)))⁻¹ = b
  generalize g⁻¹ = g'
  field_simp

/-- The first factor for the model sequence: `F_r = τ G₁(1/r)`, `r ≥ 4`. -/
theorem p2M_ratioRoot_model (c : ℕ → ℝ) (A τ g : ℝ) (hA : A ≠ 0) (hτ : 0 < τ)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = A * (τ ^ r)⁻¹ * (r : ℝ) ^ g) (r : ℕ) (hr : 4 ≤ r) :
    p2M_ratioRoot c r = τ * p2M_ratioG1 g (1 / (r : ℝ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  set q : ℝ := ((m + 1 : ℕ) : ℝ) * m / (((m + 3 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) with hq
  have hq0 : 0 < q := by positivity
  have h1 : c (m + 3 - 2) * c (m + 3 - 3) / (c (m + 3) * c (m + 3 - 1)) = τ ^ 4 * q ^ g := by
    rw [show m + 3 - 2 = m + 1 by omega, show m + 3 - 3 = m by omega,
      show m + 3 - 1 = m + 2 by omega, hc (m + 1) (by omega), hc (m + 3) (by omega),
      hc m (by omega), hc (m + 2) (by omega), hq, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hm1.le hm.le, Real.mul_rpow hm3.le hm2.le]
    have e1 : ((m + 3 : ℕ) : ℝ) ^ g ≠ 0 := (Real.rpow_pos_of_pos hm3 g).ne'
    have e2 : ((m + 2 : ℕ) : ℝ) ^ g ≠ 0 := (Real.rpow_pos_of_pos hm2 g).ne'
    have e3 : τ ≠ 0 := hτ.ne'
    generalize ((m + 3 : ℕ) : ℝ) ^ g = u at *
    generalize ((m + 2 : ℕ) : ℝ) ^ g = v at *
    generalize ((m + 1 : ℕ) : ℝ) ^ g = w at *
    generalize (m : ℝ) ^ g = z at *
    rw [show τ ^ (m + 3) = τ ^ m * τ ^ 3 by ring, show τ ^ (m + 2) = τ ^ m * τ ^ 2 by ring,
      show τ ^ (m + 1) = τ ^ m * τ by ring]
    field_simp
  have e4 : 1 - 2 * (1 / ((m + 3 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) := by
    field_simp
    push_cast
    ring
  have e5 : 1 - 3 * (1 / ((m + 3 : ℕ) : ℝ)) = (m : ℝ) / ((m + 3 : ℕ) : ℝ) := by
    field_simp
    push_cast
    ring
  have e6 : 1 - 1 / ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) / ((m + 3 : ℕ) : ℝ) := by
    field_simp
    push_cast
    ring
  have h2 : Real.log q = Real.log (1 - 2 * (1 / ((m + 3 : ℕ) : ℝ))) +
      Real.log (1 - 3 * (1 / ((m + 3 : ℕ) : ℝ))) - Real.log (1 - 1 / ((m + 3 : ℕ) : ℝ)) := by
    rw [e4, e5, e6, ← Real.log_mul (by positivity) (by positivity),
      ← Real.log_div (by positivity) (by positivity), hq]
    congr 1
    field_simp
  rw [p2M_ratioRoot, h1, Real.mul_rpow (by positivity) (by positivity), p2M_ratioG1, ← h2]
  congr 1
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
    norm_num
  · rw [← Real.rpow_mul hq0.le, Real.rpow_def_of_pos hq0]
    congr 1
    ring

/-- The second factor for the model sequence: `E_r = G₂(1/r)` for all large `r`. -/
theorem p2M_ratioExp_model (c : ℕ → ℝ) (A τ g : ℝ) (hA : A ≠ 0) (hτ : 0 < τ) (hg : g ≠ 0)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = A * (τ ^ r)⁻¹ * (r : ℝ) ^ g) :
    ∀ᶠ r : ℕ in atTop, p2M_ratioExp c r = p2M_ratioG2 g (1 / (r : ℝ)) := by
  have hlim : Tendsto (fun r : ℕ ↦ 1 / (r : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨h1, h2⟩ := p2M_sigma_spec
  obtain ⟨h5, h6, h7⟩ := p2M_ratioDelta_spec
  have hσ : ∀ᶠ x in 𝓝 (0 : ℝ), p2M_sigma x ≠ 0 :=
    h1.continuousAt.eventually_ne (by rw [h2]; norm_num)
  have hδ : ∀ᶠ x in 𝓝 (0 : ℝ), p2M_ratioDelta x ≠ 0 :=
    h5.continuousAt.eventually_ne (by rw [h6]; norm_num)
  filter_upwards [hlim.eventually hσ, hlim.eventually hδ, eventually_ge_atTop 8] with r h8 h9 hr
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 (by omega)
  have hr2 : (2 : ℝ) < r := by exact_mod_cast (by omega : 2 < r)
  have hx0 : 1 / (r : ℝ) ≠ 0 := by positivity
  have hx2 : 1 - 2 * (1 / (r : ℝ)) ≠ 0 := by
    have : 2 * (1 / (r : ℝ)) < 1 := by
      rw [mul_one_div, div_lt_one hr0]
      exact hr2
    linarith
  have hx : 1 / ((r - 2 : ℕ) : ℝ) = 1 / (r : ℝ) / (1 - 2 * (1 / (r : ℝ))) := by
    rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
    have : (r : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hs1 := p2M_sr_model c A τ g hA hτ hc r (by omega)
  have hs2 : p2M_sr c (r - 2) = p2M_sigmaT (1 / (r : ℝ)) / (g * (1 / (r : ℝ)) ^ 2) := by
    rw [p2M_sr_model c A τ g hA hτ hc (r - 2) (by omega), hx, p2M_sigmaT]
    generalize 1 / (r : ℝ) = x at hx0 hx2 ⊢
    generalize p2M_sigma (x / (1 - 2 * x)) = a
    field_simp
  have h10 := h7 (1 / (r : ℝ))
  rw [p2M_ratioExp, p2M_ratioG2, hs1, hs2, ← sub_div, h10]
  congr 1
  generalize 1 / (r : ℝ) = x at *
  generalize p2M_sigma x = a at *
  generalize p2M_sigmaT x = b at *
  generalize p2M_ratioDelta x = d at *
  field_simp

/-- **Audit D.03** (appendix D, l.36-39). Let `c_r = A τ^{-r} r^{γ-1}` for `r ≥ 1`, with `A ≠ 0`,
`τ > 0` (the paper's `τ_c = tanh K_c`) and `γ ≠ 1`. As `r → ∞`:
(1) the fourth root in (eq:modified-ratio) is `τ (1 - (γ-1)/r + O(r⁻²))`;
(2) the exponential factor is `1 + (γ-1)/r + O(r⁻²)`;
(3) the product, the modified ratio approximant to `τ`, is `τ (1 + O(r⁻²))`: there is no `1/r`
correction, and no value of `γ` enters the approximant. -/
theorem p2M_modified_ratio (c : ℕ → ℝ) (A τ γ : ℝ) (hA : A ≠ 0) (hτ : 0 < τ) (hγ : γ ≠ 1)
    (hc : ∀ r : ℕ, 1 ≤ r → c r = A * (τ ^ r)⁻¹ * (r : ℝ) ^ (γ - 1)) :
    (fun r : ℕ ↦ p2M_ratioRoot c r / τ - (1 - (γ - 1) / r)) =O[atTop]
        (fun r : ℕ ↦ 1 / (r : ℝ) ^ 2) ∧
      (fun r : ℕ ↦ p2M_ratioExp c r - (1 + (γ - 1) / r)) =O[atTop]
        (fun r : ℕ ↦ 1 / (r : ℝ) ^ 2) ∧
      (fun r : ℕ ↦ p2M_ratioRoot c r * p2M_ratioExp c r / τ - 1) =O[atTop]
        (fun r : ℕ ↦ 1 / (r : ℝ) ^ 2) := by
  have hlim : Tendsto (fun r : ℕ ↦ 1 / (r : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  obtain ⟨a1, a2, a3⟩ := p2M_ratioG1_spec (γ - 1)
  obtain ⟨b1, b2, b3⟩ := p2M_ratioG2_spec (γ - 1)
  have hpow : ∀ r : ℕ, (1 / (r : ℝ)) ^ 2 = 1 / (r : ℝ) ^ 2 := fun r ↦ by
    rw [div_pow, one_pow]
  have hroot : ∀ᶠ r : ℕ in atTop, p2M_ratioRoot c r / τ = p2M_ratioG1 (γ - 1) (1 / (r : ℝ)) := by
    filter_upwards [eventually_ge_atTop 4] with r hr
    rw [p2M_ratioRoot_model c A τ (γ - 1) hA hτ hc r hr, mul_div_cancel_left₀ _ hτ.ne']
  have hexp := p2M_ratioExp_model c A τ (γ - 1) hA hτ (sub_ne_zero.2 hγ) hc
  refine ⟨?_, ?_, ?_⟩
  · have h := (p2M_taylor_one _ 1 _ a1 a2 a3).comp_tendsto hlim
    refine h.congr' ?_ (Eventually.of_forall fun r ↦ hpow r)
    filter_upwards [hroot] with r hr
    simp only [Function.comp_apply]
    rw [hr]
    ring
  · have h := (p2M_taylor_one _ 1 _ b1 b2 b3).comp_tendsto hlim
    refine h.congr' ?_ (Eventually.of_forall fun r ↦ hpow r)
    filter_upwards [hexp] with r hr
    simp only [Function.comp_apply]
    rw [hr]
    ring
  · have h3 : HasDerivAt (fun x ↦ p2M_ratioG1 (γ - 1) x * p2M_ratioG2 (γ - 1) x) 0 0 := by
      refine (a3.fun_mul b3).congr_deriv ?_
      rw [a2, b2]
      ring
    have h := (p2M_taylor_one _ 1 0 (a1.fun_mul b1) (by rw [a2, b2, mul_one]) h3).comp_tendsto hlim
    refine h.congr' ?_ (Eventually.of_forall fun r ↦ hpow r)
    filter_upwards [hroot, hexp] with r hr hr2
    simp only [Function.comp_apply]
    rw [← hr, ← hr2]
    ring

end Ising3D
