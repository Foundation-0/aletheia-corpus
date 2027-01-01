import Ising.PaperII.Results.Definitions.ExactSolution
import Ising.PaperII.Results.CriticalPhenomena.TemperatureAndHeatBounds
import Ising.Shared.Criticality.Magnetization.MagContinuity
import Ising.PaperII.MagneticField.Correlations.Main

/-!
# Paper II, revision 84385d0: new results, part B

Theorems: heat_exponent_lt_one, susceptibility_disordered, critical_error, one_sided_derivatives.

The statements are word for word the challenge theorems of `IsingGaloisPressure/Challenge.lean`.
-/

set_option autoImplicit false

open Polynomial Filter Topology Metric MeasureTheory Asymptotics
open scoped PowerSeries

noncomputable section

namespace IsingGalois

/-- The challenge's critical coupling is positive. -/
theorem chR84B_aux_critCoupling_pos : 0 < critCoupling :=
  chCr_aux_critCoupling_eq ▸ Ising3D.criticalCoupling_pos

/-- `p(τ) = ψ_3D(e^{-4K}, 0)` with `K = K_c (1 - τ)`. -/
theorem chR84B_aux_heatP_eq (τ : ℝ) :
    heatP τ = pressure3D (Real.exp (-4 * (critCoupling * (1 - τ)))) 0 := by
  rw [heatP, mul_assoc]

/-- `p` is `3 K_c`-Lipschitz on `(0, 1)` (the pressure is `3`-Lipschitz in `K`). -/
theorem chR84B_aux_heatP_lip (a b : ℝ) (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    dist (heatP a) (heatP b) ≤ 3 * critCoupling * dist a b := by
  have hc := chR84B_aux_critCoupling_pos
  have hmem : ∀ τ ∈ Set.Ioo (0 : ℝ) 1,
      Real.exp (-4 * (critCoupling * (1 - τ))) ∈ Set.Ioc (0 : ℝ) 1 :=
    fun τ hτ ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by nlinarith [hτ.2])⟩
  have h := chCr_aux_pressure3D_abs _ _ (hmem a ha) (hmem b hb)
  rw [chCr_aux_couplingOf_exp, chCr_aux_couplingOf_exp] at h
  rw [Real.dist_eq, Real.dist_eq, chR84B_aux_heatP_eq, chR84B_aux_heatP_eq]
  have e : critCoupling * (1 - a) - critCoupling * (1 - b) = critCoupling * (b - a) := by ring
  rw [e, abs_mul, abs_of_pos hc, abs_sub_comm b a] at h
  linarith

/-- `-3 K_c ≤ p'(τ)` on `(0, 1)`. -/
theorem chR84B_aux_heatP_deriv_ge (τ : ℝ) (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    -(3 * critCoupling) ≤ deriv heatP τ := by
  have hc := chR84B_aux_critCoupling_pos
  have h3 : 0 ≤ 3 * critCoupling := by positivity
  have hlip : LipschitzOnWith (3 * critCoupling).toNNReal heatP (Set.Ioo 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    rw [Real.coe_toNNReal _ h3]
    exact chR84B_aux_heatP_lip a b ha hb
  have h := norm_deriv_le_of_lipschitzOn (isOpen_Ioo.mem_nhds hτ) hlip
  rw [Real.coe_toNNReal _ h3, Real.norm_eq_abs] at h
  linarith [neg_abs_le (deriv heatP τ)]

/-- If `p'' ≥ (A/2) τ^{-α}` on `(0, τ₀)` with `α ≥ 1`, then `p' - (A/2) log` is monotone there:
for `0 < τ < τ₁ < τ₀`, `τ₁ ≤ 1`, `p'(τ) - (A/2) log τ ≤ p'(τ₁) - (A/2) log τ₁`. -/
theorem chR84B_aux_heat_mono (ε A α τ₀ τ₁ τ : ℝ) (hA : 0 < A) (hα : 1 ≤ α) (hτ₀ε : τ₀ ≤ ε)
    (hτ₁ : τ₁ < τ₀) (hτ₁1 : τ₁ ≤ 1) (hτ0 : 0 < τ) (hτ : τ < τ₁)
    (hp' : ∀ s ∈ Set.Ioo 0 ε, HasDerivAt (deriv heatP) (deriv (deriv heatP) s) s)
    (hloc : ∀ s ∈ Set.Ioo 0 τ₀, (1 - 1 / 2) * (A * s ^ (-α)) ≤ deriv (deriv heatP) s) :
    deriv heatP τ - A / 2 * Real.log τ ≤ deriv heatP τ₁ - A / 2 * Real.log τ₁ := by
  have hder : ∀ s ∈ Set.Icc τ τ₁, HasDerivAt (fun s ↦ deriv heatP s - A / 2 * Real.log s)
      (deriv (deriv heatP) s - A / 2 * s⁻¹) s := by
    intro s hs
    have hs0 : 0 < s := hτ0.trans_le hs.1
    exact (hp' s ⟨hs0, by linarith [hs.2]⟩).sub ((Real.hasDerivAt_log hs0.ne').const_mul _)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ _ hτ
    (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hder s (Set.Ioo_subset_Icc_self hs))
  have hc0 : 0 < c := hτ0.trans hc.1
  have hpow : c⁻¹ ≤ c ^ (-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hc0 (by linarith [hc.2]) (by linarith)
  have hlow := hloc c ⟨hc0, hc.2.trans hτ₁⟩
  have hm := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ A / 2)
  have hnn : 0 ≤ deriv (deriv heatP) c - A / 2 * c⁻¹ := by nlinarith
  rw [hceq, le_div_iff₀ (sub_pos.2 hτ), zero_mul] at hnn
  linarith

/-- For `0 < y ≤ 1` with `Σ_{n ≥ 1} m_n(y) < ∞`, the magnetization has derivative
`1 + Σ_{n ≥ 1} m_n(y)` at `h = 0` (it is odd, and `m(y, h)/h → χ` as `h ↓ 0`). -/
theorem chR84B_aux_mag_hasDerivAt (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hs : Summable fun n : ℕ ↦ Ising3D.exAE_M (n + 1) (couplingOf y)) :
    HasDerivAt (magnetization y)
      (1 + ∑' n : ℕ, Ising3D.exAE_M (n + 1) (couplingOf y)) 0 := by
  have hK := chCr_aux_couplingOf_nonneg y hy0 hy1
  have hm : magnetization y = Ising3D.exAG_mag (couplingOf y) := by
    rw [chP_aux_magnetization_eq y hy0 hy1, ch_couplingOf_eq]
  rw [hm]
  set m := Ising3D.exAG_mag (couplingOf y) with hmdef
  have hodd : ∀ h : ℝ, m (-h) = -m h := by
    intro h
    have e := deriv_comp_neg (f := fun h ↦ Ising3D.pressure (fun _ ↦ couplingOf y) h) (x := h)
    have e2 : (fun x ↦ Ising3D.pressure (fun _ ↦ couplingOf y) (-x)) =
        fun x ↦ Ising3D.pressure (fun _ ↦ couplingOf y) x :=
      funext fun x ↦ Ising3D.pressure_neg_field _ x
    rw [e2] at e
    simp only [hmdef, Ising3D.exAG_mag]
    linarith
  have hm0 : m 0 = 0 := by
    have := hodd 0
    rw [neg_zero] at this
    linarith
  have hr := Ising3D.exAP_susceptibility_tendsto_real _ hK hs
  rw [← Ising3D.exAP_chi, hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT]
  have hneg := tendsto_neg_nhdsLT (a := (0 : ℝ))
  rw [neg_zero] at hneg
  refine Tendsto.sup ((hr.comp hneg).congr fun t ↦ ?_) (hr.congr fun t ↦ ?_)
  · simp only [Function.comp_apply, zero_add, hm0, sub_zero, smul_eq_mul]
    rw [div_eq_inv_mul, inv_neg]
    change -t⁻¹ * m (-t) = t⁻¹ * m t
    rw [hodd]
    ring
  · simp only [zero_add, hm0, sub_zero, smul_eq_mul]
    rw [div_eq_inv_mul]

set_option linter.unusedVariables false in
/-- **C83 (section 8.2: `α < 1`).** (08:155-157 of 7431775a) "Thus `p'` is bounded and
(eq:heat-singularity) implies `α < 1` by integration." Hypotheses exactly those of C68. Revision
6a8987da drops the smoothness assumption (08:190-191); C111 states this result under the power law
alone. -/
theorem heat_exponent_lt_one (ε A α : ℝ) (hε : 0 < ε) (hA : 0 < A) (hα : 0 < α)
    (hC2 : ContDiffOn ℝ 2 heatP (Set.Ioo 0 ε))
    (hsing : Asymptotics.IsEquivalent (𝓝[>] 0)
      (fun τ : ℝ ↦ (1 - τ) ^ 2 * deriv (deriv heatP) τ) (fun τ : ℝ ↦ A * τ ^ (-α))) :
    α < 1 := by
  by_contra hα1
  push Not at hα1
  obtain ⟨-, hp'⟩ := chCr_aux_heat_C2 ε hC2
  obtain ⟨τ₀, hτ₀, hτε, hloc⟩ := chCr_aux_heat_local ε A α (1 / 2) hε hA (by norm_num)
    (chCr_aux_heat_equiv A α hsing)
  set τ₁ : ℝ := min (τ₀ / 2) (1 / 2) with hτ₁
  have hτ₁0 : 0 < τ₁ := lt_min (by linarith) (by norm_num)
  have hτ₁a : τ₁ < τ₀ := (min_le_left _ _).trans_lt (by linarith)
  have hτ₁b : τ₁ ≤ 1 / 2 := min_le_right _ _
  set L : ℝ := 2 / A * (-(3 * critCoupling) - deriv heatP τ₁) + Real.log τ₁ with hL
  set τ : ℝ := min (τ₁ / 2) (Real.exp (L - 1)) with hτ
  have hτ0 : 0 < τ := lt_min (by linarith) (Real.exp_pos _)
  have hτ1 : τ < τ₁ := (min_le_left _ _).trans_lt (by linarith)
  have hlog : Real.log τ ≤ L - 1 := by
    rw [← Real.log_exp (L - 1)]
    exact Real.log_le_log hτ0 (min_le_right _ _)
  have h1 := chR84B_aux_heat_mono ε A α τ₀ τ₁ τ hA hα1 hτε hτ₁a (by linarith) hτ0 hτ1 hp'
    fun s hs ↦ (hloc s hs).1
  have h2 := chR84B_aux_heatP_deriv_ge τ ⟨hτ0, by linarith⟩
  have hAL : A / 2 * L = -(3 * critCoupling) - deriv heatP τ₁ + A / 2 * Real.log τ₁ := by
    rw [hL]
    field_simp
  have h3 := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ A / 2)
  nlinarith

/-- **C87 (the susceptibility above `T_c`).** (09:47-48; 01:69-71, 01:275-278 of 7431775a) "Above
`T_c` their sum is the reduced susceptibility minus one": for `K < K_c` the moments are summable and
`χ₂ = ∂_h m(y, h)|_{h=0} = ∂_h² ψ_3D(y, 0) = 1 + Σ m_n(y)` (C75 proves this only near `K = 0`). In
6a8987da the sentence reads "`X_N(y) ≤ F_y(1) = χ₂`" (08:99), and C103 bounds the moments uniformly.
-/
theorem susceptibility_disordered (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hK : couplingOf y < critCoupling) :
    Summable (fun n : ℕ ↦ moment (n + 1) y) ∧
    HasDerivAt (magnetization y) (1 + ∑' n : ℕ, moment (n + 1) y) 0 ∧
    iteratedDeriv 2 (pressure3D y) 0 = 1 + ∑' n : ℕ, moment (n + 1) y := by
  have hmom : ∀ n : ℕ, moment (n + 1) y = Ising3D.exAE_M (n + 1) (couplingOf y) := fun n ↦
    chP_aux_moment_eq (n + 1) (by omega) y hy0
  have hs : Summable fun n : ℕ ↦ Ising3D.exAE_M (n + 1) (couplingOf y) := by
    obtain ⟨M, hM⟩ := critical_polynomial_growth.1 y hy0 hy1 hK
    refine summable_of_sum_range_le (c := M - 1)
      (fun n ↦ Ising3D.exAP_M_nonneg _ (chCr_aux_couplingOf_nonneg y hy0 hy1) _) fun N ↦ ?_
    have := hM N
    rw [chCr_aux_critX_eq N y hy0, chP_aux_sum_Icc_eq] at this
    linarith
  have hder := chR84B_aux_mag_hasDerivAt y hy0 hy1 hs
  simp only [hmom]
  refine ⟨hs, hder, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hder.deriv

/-- **C88 (the error at `T_c`).** (01:271-272, 09:43-44 of 7431775a) "At the critical temperature
the error is `o(N^{-1/2})` since the spontaneous magnetization vanishes." In 6a8987da: 09:47-49. In
ca0b15f7 the conclusions no longer repeat this; the introduction states it (01:272-273). -/
theorem critical_error :
    spontaneousMag (Real.exp (-4 * critCoupling)) = 0 ∧
    (fun N : ℕ ↦ truncatedPressure N (Real.exp (-4 * critCoupling)) 0 -
        pressure3D (Real.exp (-4 * critCoupling)) 0) =o[atTop]
      (fun N : ℕ ↦ 1 / Real.sqrt N) := by
  have hc := chR84B_aux_critCoupling_pos
  have hy0 : 0 < Real.exp (-4 * critCoupling) := Real.exp_pos _
  have hy1 : Real.exp (-4 * critCoupling) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hsp : spontaneousMag (Real.exp (-4 * critCoupling)) = 0 := by
    rw [chCr_aux_spontaneousMag_eq _ hy0 hy1, chCr_aux_couplingOf_exp, chCr_aux_critCoupling_eq]
    exact Ising3D.spontaneousMagnetization_criticalCoupling
  refine ⟨hsp, ?_⟩
  have h := (zero_field_remainder _ hy0 hy1).2.2
  rw [hsp, zero_div] at h
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 (h.congr' ?_)
  · filter_upwards [eventually_ge_atTop 1] with N hN hz
    have : (0 : ℝ) < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
    exact absurd hz (one_div_pos.2 this).ne'
  · filter_upwards with N
    rw [div_div_eq_mul_div, div_one, mul_comm]

/-- **C89 (the cusp at zero field).** (09:34-36 of 7431775a) "In the ordered phase the limiting
pressure has right and left derivatives `m_sp(y)` and `-m_sp(y)` there", and (01:38-40, 01:232-233)
the cusp below `T_c`, which "precludes a Taylor expansion in `h` about zero". In 6a8987da the
conclusions say that the magnetization "jumps by `2 m_sp(y)` as `h` increases through zero"
(09:38-40), which is C109. -/
theorem one_sided_derivatives (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    HasDerivWithinAt (pressure3D y) (spontaneousMag y) (Set.Ici 0) 0 ∧
    HasDerivWithinAt (pressure3D y) (-spontaneousMag y) (Set.Iic 0) 0 ∧
    (critCoupling < couplingOf y →
      0 < spontaneousMag y ∧ ¬ DifferentiableAt ℝ (pressure3D y) 0) := by
  have hK := chCr_aux_couplingOf_nonneg y hy0 hy1
  have hfun : pressure3D y = fun h : ℝ ↦ Ising3D.pressure (fun _ ↦ couplingOf y) h := by
    funext h
    rw [ch_pressure3D_eq y hy0 hy1 h, Ising3D.p2F_psi3D, ch_couplingOf_eq]
  rw [chCr_aux_spontaneousMag_eq y hy0 hy1, hfun]
  obtain ⟨h1, h2⟩ := Ising3D.exAP_main_J61_derivatives (couplingOf y) hK
  refine ⟨h1, h2, fun hlt ↦ ?_⟩
  rw [chCr_aux_critCoupling_eq] at hlt
  exact ⟨Ising3D.spontaneousMagnetization_pos_of_criticalCoupling_lt hlt,
    Ising3D.exAP_not_differentiable _ hlt⟩

end IsingGalois
