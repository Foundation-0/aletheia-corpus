import Ising.PaperII.Moments.Thermodynamics.Definitions
import Ising.PaperII.Moments.Heights.Moment
import Ising.PaperII.Moments.Measures.Moments
import Ising.Shared.Pressure.LeeYang.CircleMoments

/-!
# Stage ExAG: the thermodynamic measure `ν_K` and its moments

Bulk part of tex 639-644 of `cubic_ising_onsager.tex` (inventory entry J43): the thermodynamic
measure `ν_K = exAG_nu K` is a probability measure carried by `[0,1]`, its moments are
`M_n(K) = 2 d(K)^n B_n(y)` (`exAE_M`, with `M_0 = 1`), it is the only probability measure on
`[0,1]` with these moments (the determinate Hausdorff moment problem), and `ν_0 = δ_0`.

* `exAG_mu_spec`, `exAG_mu_unique`: the defining property of the Lee–Yang measure `exAG_mu K`
  and its uniqueness (bridge to `exists_leeYang_measure`, `leeYang_measure_form`);
* `exAG_nu_support`, `exAG_nu_moment`, `exAG_moment_eq`: support and moments of `ν_K`;
* `exAG_nu_unique`: uniqueness from the moments of order `n ≥ 1`;
* `exAG_nu_zero`: `ν_0 = δ_0`.

The paper obtains `ν_K` as the weak limit of the folded empirical measures of the zeros on tori
(stage ExAH); here it is the push-forward of the library Lee–Yang measure under the fold.
-/

open MeasureTheory Polynomial

set_option autoImplicit false

namespace Ising3D

/-- The defining property of the Lee–Yang measure `μ_K = exAG_mu K` for `K ≥ 0`: an
inversion-invariant probability measure on the circle with cosine moments `-n b_n(K)`. -/
theorem exAG_mu_spec (K : ℝ) (hK : 0 ≤ K) :
    IsProbabilityMeasure (exAG_mu K) ∧ (exAG_mu K).map (fun z ↦ z⁻¹) = exAG_mu K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∫ z : Circle, ((z : ℂ) ^ n).re ∂(exAG_mu K) = -(n : ℝ) * mayerCoeff n K := by
  simp only [exAG_mu, hK, ↓reduceDIte]
  exact Classical.choose_spec (exists_leeYang_measure K hK)

/-- `exAG_mu K` is a probability measure for every real `K` (for `K < 0` it is a Dirac mass). -/
instance exAG_mu_isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (exAG_mu K) := by
  by_cases hK : 0 ≤ K
  · exact (exAG_mu_spec K hK).1
  · simp only [exAG_mu, hK, ↓reduceDIte]
    infer_instance

/-- Uniqueness of the Lee–Yang measure (bridge to `leeYang_measure_form`): for `K ≥ 0`, every
inversion-invariant probability measure on the circle with cosine moments `-n b_n(K)` is
`exAG_mu K`. Hence the choice made in the definition of `exAG_mu` is harmless. -/
theorem exAG_mu_unique (K : ℝ) (hK : 0 ≤ K) (μ : Measure Circle)
    (hμ : IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
      ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K) :
    μ = exAG_mu K := by
  obtain ⟨hp, hinv, hmom⟩ := hμ
  obtain ⟨-, hinv', hmom'⟩ := exAG_mu_spec K hK
  exact circle_measure_eq_of_re_moments μ (exAG_mu K) hinv hinv' fun n hn ↦ by
    rw [hmom n hn, hmom' n hn]

/-- The fold `z ↦ (1 + Re z)/2` of (ons:fold) is continuous on the circle. -/
theorem exAG_fold_continuous : Continuous fun z : Circle ↦ (1 + (z : ℂ).re) / 2 :=
  (continuous_const.add (Complex.continuous_re.comp continuous_subtypeVal)).div_const 2

/-- The fold `z ↦ (1 + Re z)/2` of (ons:fold) is measurable. -/
theorem exAG_fold_measurable : Measurable fun z : Circle ↦ (1 + (z : ℂ).re) / 2 :=
  exAG_fold_continuous.measurable

/-- The fold maps the circle into `[0,1]`: `0 ≤ (1 + Re z)/2 ≤ 1` for `|z| = 1`. -/
theorem exAG_fold_mem (z : Circle) : (1 + (z : ℂ).re) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.1 (Complex.abs_re_le_norm (z : ℂ))
  rw [Circle.norm_coe] at h
  constructor <;> linarith [h.1, h.2]

/-- `ν_K = exAG_nu K` is a probability measure (for every real `K`). -/
instance exAG_nu_isProbabilityMeasure (K : ℝ) : IsProbabilityMeasure (exAG_nu K) :=
  (Measure.isProbabilityMeasure_map_iff exAG_fold_measurable.aemeasurable).2 inferInstance

/-- `ν_K` is carried by `[0,1]`. -/
theorem exAG_nu_support (K : ℝ) : exAG_nu K (Set.Icc 0 1)ᶜ = 0 := by
  rw [exAG_nu, Measure.map_apply exAG_fold_measurable measurableSet_Icc.compl]
  have : (fun z : Circle ↦ (1 + (z : ℂ).re) / 2) ⁻¹' (Set.Icc 0 1)ᶜ = ∅ := by
    ext z
    simpa using exAG_fold_mem z
  rw [this, measure_empty]

/-- Integrals against `ν_K` are integrals of the folded function against the Lee–Yang measure. -/
theorem exAG_integral_nu (K : ℝ) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (exAG_nu K)) :
    ∫ t, f t ∂(exAG_nu K) = ∫ z : Circle, f ((1 + (z : ℂ).re) / 2) ∂(exAG_mu K) :=
  integral_map exAG_fold_measurable.aemeasurable hf

/-- **The moments of `ν_K` (ons:moment, first equality; tex 641-643).** For `K ≥ 0` and every
`n ≥ 0`: `∫ λ^n dν_K(λ) = M_n(K)`, where `M_0 = 1` and `M_n(K) = 2 d(K)^n B_n(e^{-4K})` for
`n ≥ 1` (`exAE_M`). -/
theorem exAG_nu_moment (K : ℝ) (hK : 0 ≤ K) (n : ℕ) :
    ∫ t, t ^ n ∂(exAG_nu K) = exAE_M n K := by
  rw [exAG_integral_nu K _ (continuous_pow n).aestronglyMeasurable]
  exact exAE_moment_M K (exAG_mu K) (exAG_mu_spec K hK) n

/-- The generic moments `exAB_moment` of `ν_K` are the `M_n(K)`. -/
theorem exAG_moment_eq (K : ℝ) (hK : 0 ≤ K) (n : ℕ) : exAB_moment (exAG_nu K) n = exAE_M n K :=
  exAG_nu_moment K hK n

/-- For `n ≥ 1`, `M_n(K) = 2 d(K)^n B_n(y)` with `y = e^{-4K}` (the definition of `exAE_M`,
second relation of (ons:moment) in `B_n` form). -/
theorem exAG_M_eq (K : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    exAE_M n K = 2 * exAE_d K ^ n * aeval (exAE_y K) (exAE_B n) := by
  have h : n ≠ 0 := by omega
  simp only [exAE_M, h, ↓reduceIte]

/-- **Uniqueness of `ν_K` (the determinate Hausdorff moment problem, tex 640-644).** For `K ≥ 0`,
every probability measure carried by `[0,1]` whose moments of order `n ≥ 1` are the `M_n(K)` is
`ν_K`: "the moments determine the measure uniquely". -/
theorem exAG_nu_unique (K : ℝ) (hK : 0 ≤ K) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0) (h : ∀ n : ℕ, 1 ≤ n → ∫ t, t ^ n ∂ν = exAE_M n K) :
    ν = exAG_nu K :=
  exAB_determinacy ν (exAG_nu K) hν (exAG_nu_support K) fun n hn ↦ by
    rw [exAG_moment_eq K hK n]
    exact h n hn

/-- At `K = 0` the thermal factor vanishes: `d(0) = 0`. -/
theorem exAG_d_zero : exAE_d 0 = 0 := by
  simp [exAE_d, exAE_y]

/-- At `K = 0` all moments of order `n ≥ 1` vanish: `M_n(0) = 0`. -/
theorem exAG_M_zero_coupling (n : ℕ) (hn : 1 ≤ n) : exAE_M n 0 = 0 := by
  have h : n ≠ 0 := by omega
  rw [exAG_M_eq 0 n hn, exAG_d_zero, zero_pow h]
  ring

/-- **`ν_0 = δ_0` (tex 641: "including at `K = 0` where it is `δ_0`").** -/
theorem exAG_nu_zero : exAG_nu 0 = Measure.dirac 0 :=
  exAB_eq_dirac_zero (exAG_nu 0) (exAG_nu_support 0) (by
    rw [exAG_moment_eq 0 le_rfl 1]
    exact exAG_M_zero_coupling 1 le_rfl)

end Ising3D
