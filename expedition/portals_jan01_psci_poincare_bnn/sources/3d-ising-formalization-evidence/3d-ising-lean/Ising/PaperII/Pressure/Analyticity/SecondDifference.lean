import Ising.PaperII.Pressure.Truncation.Append

/-!
# Paper II, stage P2M: the centred second difference and the second derivative

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.6,
`appendices/B-integer-reconstruction.tex` l.777-795 (audit entries B.80, B.81, B.82). Here
`x = -log y = 4K`, `P_N(x) = ψ^{[N]}(e^{-x}, 0)` is `p2F_PN N`, `ψ_{3D}(e^{-x}, 0)` is `p2F_Pinf`
and `D_{N,δ}(x)` is `p2F_D (p2F_PN N) δ x` (definitions of `P2FAppend.lean`).

* `p2M_second_difference_limit`: for a real function `f` which is twice differentiable at `x`
  (`f` is differentiable near `x` and `f'` is differentiable at `x`), the centred second
  difference `(f(x + δ) - 2 f(x) + f(x - δ))/δ²` tends to `f''(x)` as `δ → 0`;
* `p2M_second_difference_fourth`, `p2M_second_difference_isBigO`: if `f` has four continuous
  derivatives near `x`, the error divided by `δ²` tends to `f⁗(x)/12`; so it is `O(δ²)`;
* `p2M_pressure_second_derivative` (B.80): the iterated limit `N → ∞`, then `δ ↓ 0`;
* `p2M_pressure_difference_error` (B.81);
* `p2M_freeEnergy`, `p2M_specificHeat`: the free energy per spin and the specific heat per spin
  `c = -T ∂²f/∂T²` at zero field; `p2M_specific_heat` (B.82):
  `c(T, 0)/k_B = K² d²ψ/dK² = x² lim_{δ ↓ 0} lim_{N → ∞} D_{N,δ}(x)`.
-/

open Filter Topology

set_option autoImplicit false

namespace Ising3D

/-! ### The centred second difference of a real function -/

/-- **The centred second difference converges to the second derivative** (appendix B.6,
l.777-781). If `f` is twice differentiable at `x`, that is, `f` is differentiable in a
neighbourhood of `x` and `f'` is differentiable at `x`, then
`(f(x + δ) - 2 f(x) + f(x - δ))/δ² → f''(x)` as `δ → 0`, `δ ≠ 0`. No continuity of `f''` is
assumed. -/
theorem p2M_second_difference_limit (f : ℝ → ℝ) (x : ℝ)
    (h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) (h2 : DifferentiableAt ℝ (deriv f) x) :
    Tendsto (fun δ : ℝ ↦ p2F_D f δ x) (𝓝[≠] 0) (𝓝 (deriv (deriv f) x)) := by
  have hp : Tendsto (fun δ : ℝ ↦ x + δ) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun δ : ℝ ↦ x + δ := by fun_prop
    simpa using h.tendsto 0
  have hm : Tendsto (fun δ : ℝ ↦ x - δ) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun δ : ℝ ↦ x - δ := by fun_prop
    simpa using h.tendsto 0
  have hfx : ContinuousAt f x := h1.self_of_nhds.continuousAt
  have hd : ∀ᶠ δ in 𝓝 (0 : ℝ), HasDerivAt (fun δ ↦ f (x + δ) - 2 * f x + f (x - δ))
      (deriv f (x + δ) - deriv f (x - δ)) δ := by
    filter_upwards [hp.eventually h1, hm.eventually h1] with δ hδ1 hδ2
    have e1 : HasDerivAt (fun δ ↦ f (x + δ)) (deriv f (x + δ)) δ :=
      hδ1.hasDerivAt.comp_const_add x δ
    have e2 : HasDerivAt (fun δ ↦ f (x - δ)) (-deriv f (x - δ)) δ :=
      hδ2.hasDerivAt.comp_const_sub x δ
    exact ((e1.sub_const (2 * f x)).add e2).congr_deriv (by ring)
  refine HasDerivAt.lhopital_zero_nhdsNE (f' := fun δ ↦ deriv f (x + δ) - deriv f (x - δ))
    (g' := fun δ ↦ 2 * δ) (eventually_nhdsWithin_of_eventually_nhds hd)
    (Eventually.of_forall fun δ ↦ ?_) ?_ ?_ ?_ ?_
  · exact (hasDerivAt_pow 2 δ).congr_deriv (by norm_num)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact mul_ne_zero two_ne_zero hδ
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h := ((hfx.tendsto.comp hp).sub_const (2 * f x)).add (hfx.tendsto.comp hm)
    rw [show f x - 2 * f x + f x = 0 by ring] at h
    exact h
  · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (continuous_pow 2 : Continuous fun δ : ℝ ↦ δ ^ 2).tendsto 0
  · have h3 := hasDerivAt_iff_tendsto_slope_zero.1 h2.hasDerivAt
    have hneg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        simpa using (continuous_neg (G := ℝ)).tendsto 0
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact neg_ne_zero.2 hδ
    have h4 := ((h3.add (h3.comp hneg)).div_const 2)
    rw [add_self_div_two] at h4
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := hδ
    simp only [Function.comp_apply, smul_eq_mul, ← sub_eq_add_neg]
    field_simp
    ring

/-- **The error of the centred second difference** (appendix B.6, l.786-788), sharp form: if `f`
has four continuous derivatives near `x`, then
`((f(x + δ) - 2 f(x) + f(x - δ))/δ² - f''(x))/δ² → f⁗(x)/12` as `δ → 0`, `δ ≠ 0`. -/
theorem p2M_second_difference_fourth (f : ℝ → ℝ) (x : ℝ) (hf : ContDiffAt ℝ 4 f x) :
    Tendsto (fun δ : ℝ ↦ (p2F_D f δ x - deriv (deriv f) x) / δ ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 4 f x / 12)) := by
  have hp : Tendsto (fun δ : ℝ ↦ x + δ) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun δ : ℝ ↦ x + δ := by fun_prop
    simpa using h.tendsto 0
  have hm : Tendsto (fun δ : ℝ ↦ x - δ) (𝓝 0) (𝓝 x) := by
    have h : Continuous fun δ : ℝ ↦ x - δ := by fun_prop
    simpa using h.tendsto 0
  have hdiff : ∀ k : ℕ, k < 4 → ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ (iteratedDeriv k f) z := by
    intro k hk
    have h4 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 4 f z := hf.eventually (by norm_num)
    filter_upwards [h4] with z hz
    have h5 := (contDiffWithinAt_univ.2 hz).differentiableWithinAt_iteratedDerivWithin (m := k)
      (by exact_mod_cast hk) (by simp)
    rwa [iteratedDerivWithin_univ, differentiableWithinAt_univ] at h5
  have e0 : iteratedDeriv 0 f = f := iteratedDeriv_zero
  have e1 : iteratedDeriv 1 f = deriv f := iteratedDeriv_one
  have e2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ, e1]
  have e3 : iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
    rw [iteratedDeriv_succ, e2]
  have e4 : iteratedDeriv 4 f = deriv (deriv (deriv (deriv f))) := by
    rw [iteratedDeriv_succ, e3]
  have d0 := hdiff 0 (by norm_num)
  have d1 := hdiff 1 (by norm_num)
  have d2 := hdiff 2 (by norm_num)
  have d3 := (hdiff 3 (by norm_num)).self_of_nhds
  rw [e0] at d0
  rw [e1] at d1
  rw [e2] at d2
  rw [e3] at d3
  rw [e4]
  have hlim := (p2M_second_difference_limit (deriv (deriv f)) x d2 d3).div_const 12
  -- one step of the rule of l'Hôpital
  have hstep : Tendsto (fun δ : ℝ ↦ (deriv f (x + δ) - deriv f (x - δ) -
      2 * δ * deriv (deriv f) x) / (4 * δ ^ 3)) (𝓝[≠] 0)
      (𝓝 (deriv (deriv (deriv (deriv f))) x / 12)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun δ ↦ deriv (deriv f) (x + δ) - 2 * deriv (deriv f) x + deriv (deriv f) (x - δ))
      (g' := fun δ ↦ 12 * δ ^ 2) (eventually_nhdsWithin_of_eventually_nhds ?_)
      (Eventually.of_forall fun δ ↦ ?_) ?_ ?_ ?_ ?_
    · filter_upwards [hp.eventually d1, hm.eventually d1] with δ hδ1 hδ2
      have a1 : HasDerivAt (fun δ ↦ deriv f (x + δ)) (deriv (deriv f) (x + δ)) δ :=
        hδ1.hasDerivAt.comp_const_add x δ
      have a2 : HasDerivAt (fun δ ↦ deriv f (x - δ)) (-deriv (deriv f) (x - δ)) δ :=
        hδ2.hasDerivAt.comp_const_sub x δ
      have a3 := ((hasDerivAt_id δ).const_mul 2).mul_const (deriv (deriv f) x)
      exact ((a1.sub a2).sub a3).congr_deriv (by ring)
    · exact ((hasDerivAt_pow 3 δ).const_mul 4).congr_deriv (by norm_num; ring)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hδ)
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hc := d1.self_of_nhds.continuousAt.tendsto
      have h3 : Tendsto (fun δ : ℝ ↦ 2 * δ * deriv (deriv f) x) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun δ : ℝ ↦ 2 * δ * deriv (deriv f) x := by fun_prop
        simpa using h.tendsto 0
      have h := ((hc.comp hp).sub (hc.comp hm)).sub h3
      rw [sub_self, sub_zero] at h
      exact h
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have h : Continuous fun δ : ℝ ↦ 4 * δ ^ 3 := by fun_prop
      simpa using h.tendsto 0
    · refine hlim.congr fun δ ↦ ?_
      rw [p2F_D, div_div, mul_comm (δ ^ 2)]
  have hstep2 : Tendsto (fun δ : ℝ ↦ (f (x + δ) - 2 * f x + f (x - δ) -
      δ ^ 2 * deriv (deriv f) x) / δ ^ 4) (𝓝[≠] 0)
      (𝓝 (deriv (deriv (deriv (deriv f))) x / 12)) := by
    refine HasDerivAt.lhopital_zero_nhdsNE
      (f' := fun δ ↦ deriv f (x + δ) - deriv f (x - δ) - 2 * δ * deriv (deriv f) x)
      (g' := fun δ ↦ 4 * δ ^ 3) (eventually_nhdsWithin_of_eventually_nhds ?_)
      (Eventually.of_forall fun δ ↦ ?_) ?_ ?_ ?_ hstep
    · filter_upwards [hp.eventually d0, hm.eventually d0] with δ hδ1 hδ2
      have a1 : HasDerivAt (fun δ ↦ f (x + δ)) (deriv f (x + δ)) δ :=
        hδ1.hasDerivAt.comp_const_add x δ
      have a2 : HasDerivAt (fun δ ↦ f (x - δ)) (-deriv f (x - δ)) δ :=
        hδ2.hasDerivAt.comp_const_sub x δ
      have a3 := (hasDerivAt_pow 2 δ).mul_const (deriv (deriv f) x)
      exact (((a1.sub_const (2 * f x)).add a2).sub a3).congr_deriv (by norm_num; ring)
    · exact (hasDerivAt_pow 4 δ).congr_deriv (by norm_num)
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hδ)
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      have hc := d0.self_of_nhds.continuousAt.tendsto
      have h3 : Tendsto (fun δ : ℝ ↦ δ ^ 2 * deriv (deriv f) x) (𝓝 0) (𝓝 0) := by
        have h : Continuous fun δ : ℝ ↦ δ ^ 2 * deriv (deriv f) x := by fun_prop
        simpa using h.tendsto 0
      have h := (((hc.comp hp).sub_const (2 * f x)).add (hc.comp hm)).sub h3
      rw [show f x - 2 * f x + f x - 0 = 0 by ring] at h
      exact h
    · refine tendsto_nhdsWithin_of_tendsto_nhds ?_
      simpa using (continuous_pow 4 : Continuous fun δ : ℝ ↦ δ ^ 4).tendsto 0
  refine hstep2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : δ ≠ 0 := hδ
  rw [p2F_D]
  field_simp

/-- **The error of the centred second difference is `O(δ²)`** (appendix B.6, l.786-788) if `f` has
four continuous derivatives near `x`. -/
theorem p2M_second_difference_isBigO (f : ℝ → ℝ) (x : ℝ) (hf : ContDiffAt ℝ 4 f x) :
    (fun δ : ℝ ↦ p2F_D f δ x - deriv (deriv f) x) =O[𝓝[≠] 0] fun δ : ℝ ↦ δ ^ 2 := by
  have h := (p2M_second_difference_fourth f x hf).isBigO_one ℝ
  have h2 := h.mul (Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (𝓝[≠] 0))
  simp only [one_mul] at h2
  refine h2.congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact div_mul_cancel₀ _ (pow_ne_zero 2 hδ)

/-! ### The zero-field pressure -/

/-- **Audit B.80** (appendix B.6, l.777-785). Suppose that the zero-field pressure
`x ↦ ψ_{3D}(e^{-x}, 0)` is twice differentiable at `x > 0` (it is differentiable near `x` and its
derivative is differentiable at `x`). Then
`d²/dx² ψ_{3D}(e^{-x}, 0) = lim_{δ ↓ 0} lim_{N → ∞} D_{N,δ}(x)`: for `0 < δ ≤ x` the inner limit
exists, and the inner limits converge to the second derivative as `δ ↓ 0`. The inner limit is
also written with `limUnder`, which is the limit when it exists. -/
theorem p2M_pressure_second_derivative (x : ℝ) (hx : 0 < x)
    (h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ p2F_Pinf z)
    (h2 : DifferentiableAt ℝ (deriv p2F_Pinf) x) :
    (∀ δ : ℝ, 0 < δ → δ ≤ x →
      Tendsto (fun N : ℕ ↦ p2F_D (p2F_PN N) δ x) atTop
        (𝓝 (limUnder atTop fun N : ℕ ↦ p2F_D (p2F_PN N) δ x))) ∧
      Tendsto (fun δ : ℝ ↦ limUnder atTop fun N : ℕ ↦ p2F_D (p2F_PN N) δ x) (𝓝[>] 0)
        (𝓝 (deriv (deriv p2F_Pinf) x)) := by
  refine ⟨fun δ h0 hδ ↦ tendsto_nhds_limUnder
    ⟨_, p2F_second_difference_tendsto δ x h0 hδ⟩, ?_⟩
  have h3 := (p2M_second_difference_limit p2F_Pinf x h1 h2).mono_left
    (nhdsWithin_mono 0 fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hδ)
  refine h3.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT hx] with δ hδ
  exact (p2F_second_difference_tendsto δ x hδ.1 hδ.2).limUnder_eq.symm

/-- **Audit B.81** (appendix B.6, l.786-788). If the pressure has four continuous derivatives
near `x`, the error of the centred difference of the limiting pressure is `O(δ²)` as `δ ↓ 0`. -/
theorem p2M_pressure_difference_error (x : ℝ) (hf : ContDiffAt ℝ 4 p2F_Pinf x) :
    (fun δ : ℝ ↦ p2F_D p2F_Pinf δ x - deriv (deriv p2F_Pinf) x) =O[𝓝[>] 0] fun δ : ℝ ↦ δ ^ 2 :=
  (p2M_second_difference_isBigO p2F_Pinf x hf).mono
    (nhdsWithin_mono 0 fun δ (hδ : δ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt hδ)

/-! ### The specific heat -/

noncomputable section

/-- The zero-field free energy per spin at temperature `T`, `f(T) = -k_B T ψ_{3D}(e^{-4K}, 0)`
with `K = J/(k_B T)` (eq:model-couplings). -/
def p2M_freeEnergy (J kB T : ℝ) : ℝ := -(kB * T) * p2F_psi3D (exAE_y (J / (kB * T))) 0

/-- The specific heat per spin at zero field, `c(T, 0) = -T ∂²f/∂T²`, the thermodynamic
definition with the free energy per spin `f`. -/
def p2M_specificHeat (J kB T : ℝ) : ℝ := -T * deriv (deriv (p2M_freeEnergy J kB)) T

end

/-- The pressure as a function of `K` and of `x = 4K`:
`ψ_{3D}(e^{-4K}, 0) = p2F_Pinf (4K)`. -/
theorem p2M_psi_Pinf (K : ℝ) : p2F_psi3D (exAE_y K) 0 = p2F_Pinf (4 * K) := by
  rw [p2F_Pinf, exAE_y]
  congr 2
  ring

/-- **"At zero field `d/dK = 4 d/dx`"** (appendix B.6, l.788-789), for the second derivative: if
`ψ_{3D}(e^{-x}, 0)` is twice differentiable at `x = 4K`, then
`d²/dK² ψ_{3D}(e^{-4K}, 0) = 16 d²/dx² ψ_{3D}(e^{-x}, 0)` at `x = 4K`, and the pressure as a
function of `K` is twice differentiable at `K`. -/
theorem p2M_second_derivative_K (K : ℝ)
    (h1 : ∀ᶠ z in 𝓝 (4 * K), DifferentiableAt ℝ p2F_Pinf z)
    (h2 : DifferentiableAt ℝ (deriv p2F_Pinf) (4 * K)) :
    (∀ᶠ z in 𝓝 K, DifferentiableAt ℝ (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) z) ∧
      HasDerivAt (deriv fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0)
        (16 * deriv (deriv p2F_Pinf) (4 * K)) K := by
  have hfun : (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) = fun K ↦ p2F_Pinf (4 * K) :=
    funext p2M_psi_Pinf
  rw [hfun]
  have hc : Tendsto (fun z : ℝ ↦ 4 * z) (𝓝 K) (𝓝 (4 * K)) :=
    (continuous_const_mul (4 : ℝ)).tendsto K
  have hmul : ∀ z : ℝ, HasDerivAt (fun z : ℝ ↦ 4 * z) 4 z := fun z ↦ by
    simpa using (hasDerivAt_id z).const_mul (4 : ℝ)
  have hd : ∀ᶠ z in 𝓝 K, HasDerivAt (fun K : ℝ ↦ p2F_Pinf (4 * K))
      (deriv p2F_Pinf (4 * z) * 4) z := by
    filter_upwards [hc.eventually h1] with z hz
    exact hz.hasDerivAt.comp z (hmul z)
  refine ⟨hd.mono fun z hz ↦ hz.differentiableAt, ?_⟩
  have hd2 : HasDerivAt (fun z : ℝ ↦ deriv p2F_Pinf (4 * z) * 4)
      (deriv (deriv p2F_Pinf) (4 * K) * 4 * 4) K :=
    (h2.hasDerivAt.comp K (hmul K)).mul_const 4
  refine (hd2.congr_of_eventuallyEq (hd.mono fun z hz ↦ hz.deriv)).congr_deriv (by ring)

/-- **The thermodynamic formula for the specific heat** (appendix B.6, l.790-793, first equality,
used in the paper as the definition of `c`). For `J, k_B, T > 0` and `K = J/(k_B T)`: if the
pressure `K ↦ ψ_{3D}(e^{-4K}, 0)` is twice differentiable at `K`, then `c(T, 0) = -T ∂²f/∂T²`
satisfies `c(T, 0)/k_B = K² d²/dK² ψ_{3D}(e^{-4K}, 0)`. -/
theorem p2M_specific_heat_K (J kB T : ℝ) (hJ : 0 < J) (hk : 0 < kB) (hT : 0 < T)
    (h1 : ∀ᶠ z in 𝓝 (J / (kB * T)),
      DifferentiableAt ℝ (fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) z)
    (h2 : DifferentiableAt ℝ (deriv fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) (J / (kB * T))) :
    p2M_specificHeat J kB T / kB = (J / (kB * T)) ^ 2 *
      deriv (deriv fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) (J / (kB * T)) := by
  set g : ℝ → ℝ := fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0 with hg
  have hfree : p2M_freeEnergy J kB = fun T ↦ -(kB * T) * g (J / (kB * T)) := rfl
  have hu : ∀ z : ℝ, z ≠ 0 → HasDerivAt (fun z : ℝ ↦ J / (kB * z)) (-(J / (kB * z ^ 2))) z := by
    intro z hz
    have h3 := ((hasDerivAt_inv hz).const_mul (J / kB))
    refine (h3.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).congr_deriv ?_
    · change J / (kB * w) = J / kB * w⁻¹
      rw [← div_div, div_eq_mul_inv (J / kB) w]
    · field_simp
  have hcont : Tendsto (fun z : ℝ ↦ J / (kB * z)) (𝓝 T) (𝓝 (J / (kB * T))) :=
    (hu T hT.ne').continuousAt.tendsto
  have hne : ∀ᶠ z in 𝓝 T, z ≠ 0 := isOpen_ne.mem_nhds hT.ne'
  have hd1 : ∀ᶠ z in 𝓝 T, HasDerivAt (fun T ↦ -(kB * T) * g (J / (kB * T)))
      (-kB * g (J / (kB * z)) + J / z * deriv g (J / (kB * z))) z := by
    filter_upwards [hcont.eventually h1, hne] with z hz hz0
    have a1 : HasDerivAt (fun T : ℝ ↦ -(kB * T)) (-kB) z := by
      exact ((hasDerivAt_id z).const_mul kB).fun_neg.congr_deriv (by ring)
    have a2 := (hz.hasDerivAt).comp z (hu z hz0)
    refine (a1.mul a2).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
  have hd2 : HasDerivAt (fun z ↦ -kB * g (J / (kB * z)) + J / z * deriv g (J / (kB * z)))
      (-(J ^ 2 / (kB * T ^ 3)) * deriv (deriv g) (J / (kB * T))) T := by
    have a1 := (h1.self_of_nhds.hasDerivAt.comp T (hu T hT.ne')).const_mul (-kB)
    have a2 := h2.hasDerivAt.comp T (hu T hT.ne')
    have a3 : HasDerivAt (fun z : ℝ ↦ J / z) (-(J / T ^ 2)) T := by
      have h3 := (hasDerivAt_inv hT.ne').const_mul J
      refine (h3.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ div_eq_mul_inv J w)).congr_deriv ?_
      field_simp
    refine (a1.add (a3.mul a2)).congr_deriv ?_
    simp only [Function.comp_apply]
    field_simp
    ring
  rw [p2M_specificHeat, hfree,
    (hd2.congr_of_eventuallyEq (hd1.mono fun z hz ↦ hz.deriv)).deriv]
  field_simp

/-- **Audit B.82** (appendix B.6, l.788-795). Let `J, k_B, T > 0`, `K = J/(k_B T)`, `x = 4K`. If the
second derivative of the zero-field pressure exists (`x ↦ ψ_{3D}(e^{-x}, 0)` is twice
differentiable at `x`), the specific heat per spin satisfies
`c(T, 0)/k_B = K² d²/dK² ψ_{3D}(e^{-4K}, 0) = x² lim_{δ ↓ 0} lim_{N → ∞} D_{N,δ}(x)`. -/
theorem p2M_specific_heat (J kB T : ℝ) (hJ : 0 < J) (hk : 0 < kB) (hT : 0 < T) (K x : ℝ)
    (hK : K = J / (kB * T)) (hx : x = 4 * K)
    (h1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ p2F_Pinf z)
    (h2 : DifferentiableAt ℝ (deriv p2F_Pinf) x) :
    p2M_specificHeat J kB T / kB =
        K ^ 2 * deriv (deriv fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) K ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ x →
        Tendsto (fun N : ℕ ↦ p2F_D (p2F_PN N) δ x) atTop
          (𝓝 (limUnder atTop fun N : ℕ ↦ p2F_D (p2F_PN N) δ x))) ∧
      Tendsto (fun δ : ℝ ↦ x ^ 2 * limUnder atTop fun N : ℕ ↦ p2F_D (p2F_PN N) δ x) (𝓝[>] 0)
        (𝓝 (p2M_specificHeat J kB T / kB)) := by
  subst hx
  have hK0 : 0 < K := by
    rw [hK]
    positivity
  obtain ⟨h3, h4⟩ := p2M_second_derivative_K K h1 h2
  obtain ⟨h5, h6⟩ := p2M_pressure_second_derivative (4 * K) (by linarith) h1 h2
  have h7 : p2M_specificHeat J kB T / kB =
      K ^ 2 * deriv (deriv fun K : ℝ ↦ p2F_psi3D (exAE_y K) 0) K := by
    subst hK
    exact p2M_specific_heat_K J kB T hJ hk hT h3 h4.differentiableAt
  refine ⟨h7, h5, ?_⟩
  have h8 := h6.const_mul ((4 * K) ^ 2)
  rw [h7, h4.deriv, show K ^ 2 * (16 * deriv (deriv p2F_Pinf) (4 * K)) =
    (4 * K) ^ 2 * deriv (deriv p2F_Pinf) (4 * K) by ring]
  exact h8

end Ising3D
