import Ising.Shared.ModularForms.Ramanujan.Unique

/-!
# Convergent `q`-expansions on the upper half-plane and formal power series

A function `F` on the upper half-plane is *given by* a formal power series `p ∈ ℂ⟦X⟧`
(`ramSysQExp p F`) if `F τ = Σ pₘ qᵐ` with `q = e^{2πiτ}` (`ramSysNome`), the series converging
for every `τ`. This file provides the dictionary between operations on functions and operations
on formal power series:

* sums, differences, scalar multiples and products (Cauchy product) of functions correspond to
  the same operations on power series;
* the normalised derivative `D = (2πi)⁻¹ d/dτ` corresponds to `θ = X d/dX`
  (`ramSysQExp_theta`, termwise differentiation of a locally uniformly convergent series);
* the power series is determined by the function (`ramSysQExp_unique`).

These turn identities between holomorphic functions with convergent `q`-expansions into
identities of formal power series.
-/

open PowerSeries Complex Filter Topology
open UpperHalfPlane hiding I
open scoped Real

namespace Ising3D

/-- The nome `q = e^{2πiτ}` of a point `τ` of the upper half-plane. -/
noncomputable def ramSysNome (τ : ℍ) : ℂ := cexp (2 * π * I * τ)

/-- The nome never vanishes. -/
theorem ramSysNome_ne_zero (τ : ℍ) : ramSysNome τ ≠ 0 := Complex.exp_ne_zero _

/-- The function `F` on the upper half-plane is given by the `q`-series with the coefficients
of `p`: `F τ = Σ pₘ qᵐ`, `q = e^{2πiτ}`, with convergence at every `τ`. -/
def ramSysQExp (p : PowerSeries ℂ) (F : ℍ → ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun m : ℕ ↦ coeff m p * ramSysNome τ ^ m) (F τ)

/-- Sums of functions correspond to sums of `q`-series. -/
theorem ramSysQExp_add {p p' : PowerSeries ℂ} {F G : ℍ → ℂ} (h : ramSysQExp p F)
    (h' : ramSysQExp p' G) : ramSysQExp (p + p') (F + G) := fun τ ↦ by
  simpa [add_mul] using (h τ).add (h' τ)

/-- Differences of functions correspond to differences of `q`-series. -/
theorem ramSysQExp_sub {p p' : PowerSeries ℂ} {F G : ℍ → ℂ} (h : ramSysQExp p F)
    (h' : ramSysQExp p' G) : ramSysQExp (p - p') (F - G) := fun τ ↦ by
  simpa [sub_mul] using (h τ).sub (h' τ)

/-- Scalar multiples of functions correspond to scalar multiples of `q`-series. -/
theorem ramSysQExp_const_mul {p : PowerSeries ℂ} {F : ℍ → ℂ} (a : ℂ) (h : ramSysQExp p F) :
    ramSysQExp (C a * p) (a • F) := fun τ ↦ by
  simpa [mul_assoc] using (h τ).mul_left a

/-- Products of functions correspond to (Cauchy) products of `q`-series. -/
theorem ramSysQExp_mul {p p' : PowerSeries ℂ} {F G : ℍ → ℂ} (h : ramSysQExp p F)
    (h' : ramSysQExp p' G) : ramSysQExp (p * p') (F * G) := fun τ ↦ by
  have hf : Summable fun m : ℕ ↦ ‖coeff m p * ramSysNome τ ^ m‖ := (h τ).summable.norm
  have hg : Summable fun m : ℕ ↦ ‖coeff m p' * ramSysNome τ ^ m‖ := (h' τ).summable.norm
  have hsum := (summable_norm_sum_mul_antidiagonal_of_summable_norm hf hg).of_norm
  have hval := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg
  rw [(h τ).tsum_eq, (h' τ).tsum_eq] at hval
  have hterm : ∀ n : ℕ, coeff n (p * p') * ramSysNome τ ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff kl.1 p * ramSysNome τ ^ kl.1 * (coeff kl.2 p' * ramSysNome τ ^ kl.2) := by
    intro n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl ↦ ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hkl, pow_add]
    ring
  simp only [hterm, Pi.mul_apply, hval]
  exact hsum.hasSum

/-- The normalised derivative `D = (2πi)⁻¹ d/dτ` corresponds to `θ = X d/dX` on `q`-series. -/
theorem ramSysQExp_theta {p : PowerSeries ℂ} {F : ℍ → ℂ} (h : ramSysQExp p F) :
    ramSysQExp (X * derivative p) (Derivative.normalizedDerivOfComplex F) := by
  intro τ
  have hτ : 0 < τ.im := τ.im_pos
  set ε : ℝ := τ.im / 2 with hε
  have hε0 : 0 < ε := by positivity
  let U : Set ℂ := {z | ε < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτU : (τ : ℂ) ∈ U := by
    change ε < (τ : ℂ).im
    rw [UpperHalfPlane.coe_im]
    linarith
  let τ' : ℍ := ⟨ε * I, by simpa using hε0⟩
  let Fm : ℕ → ℂ → ℂ := fun m z ↦ coeff m p * cexp (2 * π * I * z) ^ m
  let u : ℕ → ℝ := fun m ↦ ‖coeff m p * ramSysNome τ' ^ m‖
  have hu : Summable u := (h τ').summable.norm
  have hFm : ∀ m, DifferentiableOn ℂ (Fm m) U := fun m ↦
    Differentiable.differentiableOn (by fun_prop)
  have hle : ∀ m w, w ∈ U → ‖Fm m w‖ ≤ u m := by
    intro m w hw
    have hw' : ε < w.im := hw
    simp only [Fm, u, norm_mul, norm_pow]
    gcongr
    rw [ramSysNome, Complex.norm_exp, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp [τ']
    nlinarith [Real.pi_pos]
  have key := hasSum_deriv_of_summable_norm hu hFm hU hle hτU
  have hd : ∀ m, deriv (Fm m) τ =
      2 * π * I * (coeff m (X * derivative p) * ramSysNome τ ^ m) := by
    intro m
    have h1 : HasDerivAt (fun z : ℂ ↦ cexp (2 * π * I * z))
        (cexp (2 * π * I * τ) * (2 * π * I * 1)) τ :=
      ((hasDerivAt_id (τ : ℂ)).const_mul (2 * π * I)).cexp
    have h2 := (h1.pow m).const_mul (coeff m p)
    have h3 : deriv (Fm m) τ = coeff m p * (↑m * cexp (2 * π * I * τ) ^ (m - 1) *
        (cexp (2 * π * I * τ) * (2 * π * I * 1))) := h2.deriv
    rw [h3, ramSys_coeff_theta, ramSysNome]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have heq : (fun w ↦ ∑' m, Fm m w) =ᶠ[𝓝 (τ : ℂ)] F ∘ ofComplex := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact (h ⟨w, hw⟩).tsum_eq
  rw [heq.deriv_eq] at key
  have key' := key.mul_left (2 * π * I)⁻¹
  have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [hd, inv_mul_cancel_left₀ hpi] at key'
  exact key'

/-- A `q`-series representing the zero function has vanishing coefficients. -/
theorem ramSysQExp_coeff_eq_zero (m : ℕ) :
    ∀ p : PowerSeries ℂ, ramSysQExp p 0 → coeff m p = 0 := by
  have base : ∀ p : PowerSeries ℂ, ramSysQExp p 0 → coeff 0 p = 0 := by
    intro p h
    have ht : Tendsto (0 : ℍ → ℂ) atImInfty (𝓝 (coeff 0 p)) :=
      tendsto_atImInfty_of_hasSum_qExpansion (h := 1) (c := fun m ↦ coeff m p) one_pos
        fun τ ↦ by
          simpa [Function.Periodic.qParam, ramSysNome] using h τ
    exact tendsto_nhds_unique ht tendsto_const_nhds
  induction m with
  | zero => exact base
  | succ m ih =>
    intro p h
    have hp' : ramSysQExp (PowerSeries.mk fun k ↦ coeff (k + 1) p) 0 := by
      intro τ
      have h1 := (hasSum_nat_add_iff' 1).mpr (h τ)
      have h2 := h1.mul_left (ramSysNome τ)⁻¹
      simp only [Finset.range_one, Finset.sum_singleton, base p h, zero_mul, Pi.zero_apply,
        sub_zero, mul_zero] at h2
      convert h2 using 2 with k
      · rw [coeff_mk, pow_succ]
        field_simp [ramSysNome_ne_zero τ]
    simpa using ih _ hp'

/-- A `q`-series representing the zero function is zero. -/
theorem ramSysQExp_eq_zero {p : PowerSeries ℂ} (h : ramSysQExp p 0) : p = 0 := by
  ext m
  simpa using ramSysQExp_coeff_eq_zero m p h

/-- The identity principle: a function determines its `q`-series. -/
theorem ramSysQExp_unique {p p' : PowerSeries ℂ} {F : ℍ → ℂ} (h : ramSysQExp p F)
    (h' : ramSysQExp p' F) : p = p' := by
  have h0 : ramSysQExp (p - p') 0 := by simpa using ramSysQExp_sub h h'
  exact sub_eq_zero.mp (ramSysQExp_eq_zero h0)

end Ising3D
