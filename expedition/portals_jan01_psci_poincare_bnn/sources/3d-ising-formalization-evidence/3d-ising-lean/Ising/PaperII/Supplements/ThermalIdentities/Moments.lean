import Ising.PaperII.Moments.Heights.Definitions
import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Moments.Heights.Moment
import Ising.PaperII.Moments.Tori.Definitions
import Ising.PaperII.Moments.Tori.Weak
import Ising.Shared.Criticality.Magnetization.MagContinuity
import Ising.PaperII.Results.Definitions.Model
import Ising.PaperII.Supplements.Appendices.Zeros

/-!
# Paper II, revision `fc27c1f`: new claims of the appendices (file `P2FCMoments`)

Statements designed on 17 December 2026 from the appendices of revision `fc27c1f`; see the
section comment below for the source lines and the proof route.
-/

open Polynomial Filter Topology Asymptotics MeasureTheory
open scoped PowerSeries

set_option autoImplicit false

noncomputable section

namespace Ising3D

/-! ## Statements (appendix B, l.45-52 and l.710-718)

Route for `p2FC_moussa`: `ρ = ½ · (exAH_mu K).map (fun z ↦ |arg z|)`; use `exAH_mu_spec`
(probability, inversion invariance), `exAE_q_moment` (`∫ Re z^n dμ = G_n(y)`), the fold
`(1 + Re z)/2 = cos²(θ/2)` (`exAH_fold_exp`), `exAH_nu_moment_C`,
`exAE_main_J36`. Moderate. Route for `p2FC_tail_determines`: `p2X_aux_moments`, then uniqueness of
a finite measure on `[0, 1]` from its moments (Weierstrass). Easy-moderate. -/

/-- On the unit circle, `Re z^n = cos(n |arg z|)`. -/
private theorem p2FC_aux_mo_re_pow (z : Circle) (n : ℕ) :
    ((z : ℂ) ^ n).re = Real.cos (n * |Complex.arg z|) := by
  have hc : Real.cos (n * |Complex.arg z|) = Real.cos (n * Complex.arg z) := by
    rcases abs_choice (Complex.arg z) with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  rw [hc]
  conv_lhs => rw [← Circle.exp_arg z, Circle.coe_exp, ← Complex.exp_natCast_mul]
  rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- On the unit circle, `cos^{2n}(|arg z|/2) = ((1 + Re z)/2)^n`. -/
private theorem p2FC_aux_mo_cos_half (z : Circle) (n : ℕ) :
    Real.cos (|Complex.arg z| / 2) ^ (2 * n) = ((1 + (z : ℂ).re) / 2) ^ n := by
  have h1 := p2FC_aux_mo_re_pow z 1
  rw [pow_one, Nat.cast_one, one_mul] at h1
  rw [pow_mul, Real.cos_sq, h1, mul_div_cancel₀ _ two_ne_zero]
  ring_nf

/-- The map `z ↦ |arg z|` on the unit circle is measurable. -/
private theorem p2FC_aux_mo_measurable_absArg :
    Measurable fun z : Circle ↦ |Complex.arg (z : ℂ)| :=
  (Complex.measurable_arg.comp continuous_subtypeVal.measurable).abs

/-- Unfolding `|arg|` and reflecting: for an inversion-invariant measure `μ` on the circle, the
image of `μ` under `z ↦ |arg z|`, pushed back by `θ ↦ e^{iθ}` and by `θ ↦ e^{-iθ}`, sums to
`2 μ`. -/
private theorem p2FC_aux_mo_reflect (μ : Measure Circle) (hinv : μ.map (fun z ↦ z⁻¹) = μ) :
    (μ.map fun z : Circle ↦ |Complex.arg (z : ℂ)|).map (fun θ : ℝ ↦ Circle.exp θ) +
      (μ.map fun z : Circle ↦ |Complex.arg (z : ℂ)|).map (fun θ : ℝ ↦ Circle.exp (-θ)) =
      (2 : ENNReal) • μ := by
  have hf := p2FC_aux_mo_measurable_absArg
  have he1 : Measurable fun θ : ℝ ↦ Circle.exp θ := Circle.exp.continuous.measurable
  have he2 : Measurable fun θ : ℝ ↦ Circle.exp (-θ) :=
    (Circle.exp.continuous.comp continuous_neg).measurable
  have hA : MeasurableSet {z : Circle | 0 ≤ Complex.arg (z : ℂ)} :=
    measurableSet_le measurable_const (Complex.measurable_arg.comp measurable_subtypeVal)
  ext S hS
  set A := {z : Circle | 0 ≤ Complex.arg (z : ℂ)}
  set T := (fun z : Circle ↦ z⁻¹) ⁻¹' S
  have hinvS : μ T = μ S := by
    conv_rhs => rw [← hinv]
    rw [Measure.map_apply measurable_inv hS]
  have hpos : ∀ z : Circle, z ∈ A → Circle.exp |Complex.arg (z : ℂ)| = z ∧
      Circle.exp (-|Complex.arg (z : ℂ)|) = z⁻¹ := fun z hz ↦ by
    rw [abs_of_nonneg hz, Circle.exp_neg, Circle.exp_arg]
    exact ⟨rfl, rfl⟩
  have hneg : ∀ z : Circle, z ∉ A → Circle.exp |Complex.arg (z : ℂ)| = z⁻¹ ∧
      Circle.exp (-|Complex.arg (z : ℂ)|) = z := fun z hz ↦ by
    rw [abs_of_neg (not_le.1 hz), neg_neg, Circle.exp_neg, Circle.exp_arg]
    exact ⟨rfl, rfl⟩
  rw [add_apply, Measure.map_apply he1 hS, Measure.map_apply he2 hS,
    Measure.map_apply hf (he1 hS), Measure.map_apply hf (he2 hS), smul_apply,
    smul_eq_mul, two_mul]
  set P := (fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹' ((fun θ : ℝ ↦ Circle.exp θ) ⁻¹' S)
  set Q := (fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹' ((fun θ : ℝ ↦ Circle.exp (-θ)) ⁻¹' S)
  have h1 : P ∩ A = S ∩ A := by
    ext z
    simp only [P, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨(hpos z h.2).1 ▸ h.1, h.2⟩, fun h ↦ ⟨by rw [(hpos z h.2).1]; exact h.1, h.2⟩⟩
  have h2 : P \ A = T \ A := by
    ext z
    simp only [P, T, Set.mem_sdiff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨(hneg z h.2).1 ▸ h.1, h.2⟩, fun h ↦ ⟨by rw [(hneg z h.2).1]; exact h.1, h.2⟩⟩
  have h3 : Q ∩ A = T ∩ A := by
    ext z
    simp only [Q, T, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨(hpos z h.2).2 ▸ h.1, h.2⟩, fun h ↦ ⟨by rw [(hpos z h.2).2]; exact h.1, h.2⟩⟩
  have h4 : Q \ A = S \ A := by
    ext z
    simp only [Q, Set.mem_sdiff, Set.mem_preimage]
    exact ⟨fun h ↦ ⟨(hneg z h.2).2 ▸ h.1, h.2⟩, fun h ↦ ⟨by rw [(hneg z h.2).2]; exact h.1, h.2⟩⟩
  rw [← measure_inter_add_sdiff P hA, ← measure_inter_add_sdiff Q hA, h1, h2, h3, h4]
  calc μ (S ∩ A) + μ (T \ A) + (μ (T ∩ A) + μ (S \ A))
      = (μ (S ∩ A) + μ (S \ A)) + (μ (T ∩ A) + μ (T \ A)) := by ring
    _ = μ S + μ S := by
      rw [measure_inter_add_sdiff S hA, measure_inter_add_sdiff T hA, hinvS]

/-- **(B:45-52) The normalization of Moussa.** For `K ≥ 0`, `y = e^{-4K}`, there is a measure
`ρ = dρ_{√y}` on `[0, π]` of mass `1/2` whose sum with its reflection `θ ↦ -θ` is the Lee–Yang
probability measure `μ_K` on the circle (pushed forward by `θ ↦ e^{iθ}`), and for `n ≥ 1`
`∫_0^π cos(nθ) dρ = G_n(y)/2` and `μ_n(√y) := ∫ cos^{2n}(θ/2) dρ = m_n(y)/2 = 4^{-n}(1-y)^n B_n(y)`,
with `m_n(y) = ∫ λ^n dν_K`. (The identification of `ρ` with the measure of the cited paper is a
reading; `ρ` is unique with the first four properties.) -/
theorem p2FC_moussa (K : ℝ) (hK : 0 ≤ K) :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ (Set.Icc 0 Real.pi)ᶜ = 0 ∧ ρ Set.univ = 1 / 2 ∧
      ρ.map (fun θ : ℝ ↦ Circle.exp θ) + ρ.map (fun θ : ℝ ↦ Circle.exp (-θ)) = exAH_mu K ∧
      ∀ n : ℕ, 1 ≤ n →
        ∫ θ, Real.cos (n * θ) ∂ρ = aeval (exAE_y K) (exAE_q n) / 2 ∧
        ∫ θ, Real.cos (θ / 2) ^ (2 * n) ∂ρ = (∫ x, x ^ n ∂(exAH_nu K)) / 2 ∧
        (∫ x, x ^ n ∂(exAH_nu K)) / 2 =
          (1 - exAE_y K) ^ n * aeval (exAE_y K) (exAE_B n) / 4 ^ n := by
  obtain ⟨hprob, hinv, hmom⟩ := exAH_mu_spec K hK
  have hf := p2FC_aux_mo_measurable_absArg
  have hhalf : ((2 : ENNReal)⁻¹).toReal = 1 / 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]
  refine ⟨(2 : ENNReal)⁻¹ • (exAH_mu K).map fun z : Circle ↦ |Complex.arg (z : ℂ)|,
    Measure.smul_finite _ (by simp), ?_, ?_, ?_, fun n hn ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [smul_apply, Measure.map_apply hf measurableSet_Icc.compl]
    have h : (fun z : Circle ↦ |Complex.arg (z : ℂ)|) ⁻¹' (Set.Icc 0 Real.pi)ᶜ = ∅ := by
      ext z
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩
    rw [h, measure_empty, smul_zero]
  · rw [smul_apply, Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ,
      smul_eq_mul, mul_one, one_div]
  · rw [Measure.map_smul, Measure.map_smul, ← smul_add, p2FC_aux_mo_reflect _ hinv, smul_smul,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_smul]
    all_goals exact (by fun_prop : Continuous _).measurable.aemeasurable
  · rw [integral_smul_measure, integral_map hf.aemeasurable (by fun_prop), hhalf, smul_eq_mul]
    simp_rw [← p2FC_aux_mo_re_pow]
    rw [exAE_q_moment K _ ⟨hprob, hinv, hmom⟩ n hn]
    ring
  · rw [integral_smul_measure, integral_map hf.aemeasurable (by fun_prop), hhalf, smul_eq_mul,
      exAH_nu, integral_map exAH_foldCircle_continuous.measurable.aemeasurable (by fun_prop)]
    simp_rw [p2FC_aux_mo_cos_half]
    ring
  · rw [exAH_nu_moment_C K hK n hn, (exAE_main_J36 n hn).2.1, map_mul, map_pow, map_sub,
      map_one, aeval_X]
    ring

/-- **(B:712-718) Optional strengthening.** "Any tail of the moments determines the whole
sequence": two probability measures on `[0, 1]` whose moments agree from some order `N` on are
equal. (The library has the moment form `p2X_aux_moments` and the application
`p2X_modified_rows_no_measure`; this is the measure form the paper's argument reaches: "they agree
off zero and have the same mass at zero".) -/
theorem p2FC_tail_determines (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ (Set.Icc 0 1)ᶜ = 0) (hν : ν (Set.Icc 0 1)ᶜ = 0) (N : ℕ)
    (h : ∀ n, N ≤ n → ∫ x, x ^ n ∂μ = ∫ x, x ^ n ∂ν) : μ = ν :=
  exAB_determinacy μ ν hμ hν fun n hn ↦ p2X_aux_moments μ ν hμ hν N h n hn

end Ising3D

end
