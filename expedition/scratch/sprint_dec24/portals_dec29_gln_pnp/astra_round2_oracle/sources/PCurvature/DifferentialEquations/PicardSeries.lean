import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace PCurvatureTheory
open Metric Topology Set
variable {U : Set ℂ} {z₀ : ℂ}

namespace Ode
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem primitive_le (hc : Convex ℝ U) (h₀ : z₀ ∈ U) {f g : ℂ → E} {c C : ℝ} (c₀ : 0 ≤ c) (f₀ : f z₀ = 0)
    (hf : ∀ z ∈ U, HasDerivAt f (g z) z) (hg : ∀ z ∈ U, ‖g z‖ ≤ C * c * Real.exp (C * ‖z - z₀‖)) {z : ℂ} (hz : z ∈ U) :
    ‖f z‖ ≤ c * Real.exp (C * ‖z - z₀‖) := by
  have m (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : z₀ + t • (z - z₀) ∈ U := hc.add_smul_sub_mem h₀ hz ht
  have d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => f (z₀ + t • (z - z₀))) ((z - z₀) • g (z₀ + t • (z - z₀))) t :=
    (hf _ (m t ht)).scomp t (by simpa using ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀)
  simpa using image_norm_le_of_norm_deriv_right_le_deriv_boundary (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (B := fun t => c * Real.exp (C * (t * ‖z - z₀‖))) (by simpa [f₀])
    (fun t => (((hasDerivAt_id' t).mul_const _).const_mul C).exp.const_mul c) (fun t ht => by
      grw [norm_smul, hg _ (m t (Ico_subset_Icc_self ht)), add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact le_of_eq (by ring)) (right_mem_Icc.2 zero_le_one)

theorem exists_vector [CompleteSpace E] (hU : IsOpen U) (hc : Convex ℝ U) {L : ℂ → E →L[ℂ] E} (hL : DifferentiableOn ℂ L U)
    (h₀ : z₀ ∈ U) (v : E) : ∃ y : ℂ → E, y z₀ = v ∧ ∀ z ∈ U, HasDerivAt y (L z (y z)) z := by
  have (f : ℂ → E) (hf : DifferentiableOn ℂ f U) : ∃ g : ℂ → E, g z₀ = 0 ∧ ∀ z ∈ U, HasDerivAt g (L z (f z)) z := by
    obtain ⟨g, hg⟩ := hc.exists_forall_hasDerivWithinAt (hL.clm_apply hf)
    exact ⟨(g · - g z₀), sub_self _, fun z hz => ((hg z hz).hasDerivAt (hU.mem_nhds hz)).sub_const _⟩
  choose! T T₀ hT using this
  let y (n : ℕ) : ℂ → E := Nat.rec (fun _ => v) (fun _ => T) n
  have d (n) : DifferentiableOn ℂ (y n) U := by
    induction n with
    | zero => exact differentiableOn_const v
    | succ n ih => exact fun z hz => (hT _ ih z hz).differentiableAt.differentiableWithinAt
  have y₀ (n) : y (n + 1) z₀ = 0 := T₀ _ (d n)
  refine ⟨fun z => v + ∑' n, y (n + 1) z, by simp only [y₀, tsum_zero, add_zero], fun z hz => ?_⟩
  have K : IsCompact (segment ℝ z₀ z) := by rw [segment_eq_image]; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, δ₀, hδ⟩ := K.exists_cthickening_subset_open hU (hc.segment_subset h₀ hz)
  obtain ⟨C, hC⟩ := K.cthickening.exists_bound_of_continuousOn (hL.continuousOn.mono hδ)
  obtain ⟨D, hD⟩ := (K.cthickening (r := δ)).exists_bound_of_continuousOn (f := (· - z₀)) (by fun_prop)
  have sub := thickening_subset_cthickening δ (segment ℝ z₀ z)
  have V := (convex_segment (𝕜 := ℝ) z₀ z).thickening δ
  have m₀ := self_subset_thickening δ₀ _ (left_mem_segment ℝ z₀ z)
  have m := self_subset_thickening δ₀ _ (right_mem_segment ℝ z₀ z)
  have C₀ : 0 ≤ C := (norm_nonneg _).trans (hC _ (sub m))
  have b (n) : ∀ w ∈ thickening δ (segment ℝ z₀ z), ‖y n w‖ ≤ ‖v‖ * (1 / 2) ^ n * Real.exp (2 * C * ‖w - z₀‖) := by
    induction n with
    | zero => exact fun w _ => by rw [pow_zero, mul_one]; exact le_mul_of_one_le_right (norm_nonneg v) (Real.one_le_exp (by positivity))
    | succ n ih =>
      refine fun w => primitive_le V m₀ (by positivity) (y₀ n) (fun w hw => hT _ (d n) w (hδ (sub hw))) fun w hw => ?_
      grw [(L w).le_opNorm, hC w (sub hw), ih w hw]
      exact le_of_eq (by ring)
  have := hasDerivAt_tsum_of_isPreconnected (g := fun n => y (n + 1))
    (((summable_geometric_two.mul_left ‖v‖).mul_right (Real.exp (2 * C * D))).mul_left C) isOpen_thickening V.isPreconnected
    (fun n w hw => hT _ (d n) w (hδ (sub hw))) (fun n w hw => by grw [(L w).le_opNorm, hC w (sub hw), b n w hw, hD w (sub hw)]) m₀
    (by simpa only [y₀] using summable_zero) m
  have s : Summable (y · z) := .of_norm_bounded ((summable_geometric_two.mul_left _).mul_right _) (b · z m)
  rw [← (L z).map_tsum s, s.tsum_eq_zero_add] at this
  exact this.const_add v

theorem const_of_deriv (hU : IsOpen U) (hc : Convex ℝ U) {f : ℂ → E} (h : ∀ z ∈ U, HasDerivAt f 0 z) (h₀ : z₀ ∈ U) {z : ℂ} (hz : z ∈ U) :
    f z = f z₀ :=
  hU.is_const_of_deriv_eq_zero hc.isPreconnected (fun z hz => (h z hz).differentiableAt.differentiableWithinAt) (fun z hz => (h z hz).deriv) hz h₀

end Ode

theorem exists_solution {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {U : Set ℂ} (hU : IsOpen U) (hc : Convex ℝ U)
    {a : ℂ → 𝔸} (ha : DifferentiableOn ℂ a U) {z₀ : ℂ} (h₀ : z₀ ∈ U) :
    ∃ Y : ℂ → 𝔸, Y z₀ = 1 ∧ ∀ z ∈ U, IsUnit (Y z) ∧ HasDerivAt Y (a z * Y z) z := by
  obtain ⟨Y, Y₀, hY⟩ := Ode.exists_vector hU hc ((ContinuousLinearMap.mul ℂ 𝔸).differentiable.comp_differentiableOn ha) h₀ 1
  obtain ⟨Z, Z₀, hZ⟩ := Ode.exists_vector hU hc ((ContinuousLinearMap.mul ℂ 𝔸).flip.differentiable.comp_differentiableOn ha.neg) h₀ 1
  have l (z) (hz : z ∈ U) : Z z * Y z = 1 := by
    simpa [Y₀, Z₀] using Ode.const_of_deriv hU hc (fun z hz => ((hZ z hz).mul (hY z hz)).congr_deriv (by simp [mul_assoc])) h₀ hz
  have d : DifferentiableOn ℂ (Y * Z) U := fun z hz => ((hY z hz).mul (hZ z hz)).differentiableAt.differentiableWithinAt
  have r := (d.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_const (v := 1)) hc.isPreconnected h₀ (by
    filter_upwards [hU.mem_nhds h₀, (hY _ h₀).continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds (by simp [Y₀]))] with z hz (u : IsUnit (Y z))
    exact u.mul_right_cancel (by simp [mul_assoc, l z hz]))
  exact ⟨Y, Y₀, fun z hz => ⟨⟨⟨Y z, Z z, r hz, l z hz⟩, rfl⟩, hY z hz⟩⟩

end PCurvatureTheory
