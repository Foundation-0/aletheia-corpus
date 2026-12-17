/- Reading edition
Study the inverse gamma factor including the discriminant term |discr K|^(-s/2). It is entire, vanishes at zero and is nonzero
for Re s > 0. Use the Dedekind zeta functional equation and the assumed zero-free half-plane Re s > 1/2 to derive ERH.
-/

module

public import P.Zeta.A.ArtinRiemannHypothesisStatements
public import P.Zeta.H.HeckeCharacterLFunctions
public import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace ZetaTheory.AuxiliaryInterpolation

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace DedekindZeroLocation

variable (K : Type) [Field K] [NumberField K]

theorem abs_discr_ne_zero : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def inverseGammaFactor (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem differentiable_inverseGammaFactor : Differentiable ℂ (inverseGammaFactor K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (abs_discr_ne_zero K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem inverseGammaFactor_zero : inverseGammaFactor K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold inverseGammaFactor
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem gammaC_ne_zero {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem inverseGammaFactor_ne_zero {s : ℂ} (hs : 0 < s.re) : inverseGammaFactor K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => abs_discr_ne_zero K h.1
  unfold inverseGammaFactor
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (gammaC_ne_zero hs)))

end DedekindZeroLocation

open DedekindZeroLocation

theorem erh_of_functional_equation_and_zero_free_half_plane (hDataZ : dedekindZetaFunctionalEquation) (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH := by
  intro K _ _
  obtain ⟨ξ, hXiDiff, hXiAux, hξ⟩ := hDataZ K
  obtain ⟨W, hWDiff, hWEqRegularizedZeta, hWNeZero⟩ := hERHInput K
  set H : ℂ → ℂ := fun s => ξ s * inverseGammaFactor K s with hH
  have hHDiff : Differentiable ℂ H := hXiDiff.mul (differentiable_inverseGammaFactor K)
  have hHZero : H 0 = 0 := by simp [hH, inverseGammaFactor_zero]
  have hDSlopeEqDiv : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, hHZero, sub_zero, sub_zero]
  have hDSlopeDiff : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hHDiff.differentiableOn)
  have hDSlopeEqZeta : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have hRePos : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at hRePos
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => abs_discr_ne_zero K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos hRePos
    have hC := gammaC_ne_zero hRePos
    rw [hDSlopeEqDiv s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold inverseGammaFactor
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have hWAnalytic : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := hWDiff.analyticOnNhd hU
  have hDSlopeAnalytic : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    hDSlopeDiff.differentiableOn.analyticOnNhd hU
  have hDSlopeEventuallyEqW : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [hDSlopeEqZeta s hs, hWEqRegularizedZeta s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    hDSlopeAnalytic.eqOn_of_preconnected_of_eventuallyEq hWAnalytic (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) hDSlopeEventuallyEqW
  have hDSlopeNeZero : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact hWNeZero s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [hDSlopeEqDiv s hs0, div_eq_zero_iff] at h
    have hXiZero : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (inverseGammaFactor_ne_zero K hs)
      · exact absurd h hs0
    rw [hDSlopeEqDiv _ h1s]
    simp [hH, hXiAux, hXiZero]
  refine ⟨dslope H 0, hDSlopeDiff, hDSlopeEqZeta, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (hDSlopeNeZero (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (hDSlopeNeZero s hgt)

end ZetaTheory.AuxiliaryInterpolation
