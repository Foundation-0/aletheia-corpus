import Conjectures.JeffriesDiceTournaments.TiesPath
import Conjectures.JeffriesDiceTournaments.TiesArc
import Mathlib.Tactic

/-!
# Jeffries dice ties: local decomposition

`local_decomposition`: with the path data of `im_path_limit`, a continuous `g` equal to
`Im [(2/W + Γt W) W' (1-W²)^n]` on `(0, θ1]` has
`∫_0^{θ1} g = ∫_0^r Im Γt(η) (1-η²)^n dη + Q`, `|Q| ≤ |α|(2 + Cg r)(1-3r²/8)^n`.
-/

open Complex Filter Topology Metric Set

namespace JeffriesDiceTournaments.Ties

theorem local_decomposition {Γt : ℂ → ℂ} {ρ : ℝ} (hΓ : DifferentiableOn ℂ Γt (ball 0 ρ)) (n : ℕ)
    {W W' : ℝ → ℂ} {θ1 : ℝ} (hθ1 : 0 < θ1)
    (hW : ∀ θ ∈ Ioc 0 θ1, HasDerivAt W (W' θ) θ) (hW' : ContinuousOn W' (Ioc 0 θ1))
    (hball : ∀ θ ∈ Ioc 0 θ1, W θ ∈ ball (0:ℂ) ρ) (hslit : ∀ θ ∈ Ioc 0 θ1, W θ ∈ slitPlane)
    (hW0 : Tendsto W (𝓝[>] 0) (𝓝 0)) (harg : Tendsto (fun θ => (W θ).arg) (𝓝[>] 0) (𝓝 0))
    (hr : ‖W θ1‖ ≤ 1 / 2) (hα : |(W θ1).arg| ≤ Real.pi / 6)
    {Cg : ℝ} (hG : ∀ τ : ℂ, ‖τ‖ = ‖W θ1‖ → ‖Γt τ‖ ≤ Cg)
    {g : ℝ → ℝ} (hg : Continuous g)
    (hgW : ∀ θ ∈ Ioc 0 θ1, g θ = ((2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im) :
    ∃ Q : ℝ, |Q| ≤ |(W θ1).arg| * (2 + Cg * ‖W θ1‖) * (1 - 3 / 8 * ‖W θ1‖ ^ 2) ^ n ∧
      (∫ θ in (0:ℝ)..θ1, g θ) =
        (∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n) + Q := by
  have hlim := im_path_limit hΓ n hθ1 hW hW' hball hslit hW0 harg
  set A : ℝ := ∫ η in (0:ℝ)..‖W θ1‖, (Γt (η : ℂ)).im * (1 - (η : ℝ) ^ 2) ^ n with hA
  set Q : ℝ := (∫ t in (0:ℝ)..(W θ1).arg,
          (2 / (‖W θ1‖ * Complex.exp (t * Complex.I)) +
            Γt (‖W θ1‖ * Complex.exp (t * Complex.I))) *
          (1 - (‖W θ1‖ * Complex.exp (t * Complex.I)) ^ 2) ^ n *
          (Complex.I * (‖W θ1‖ * Complex.exp (t * Complex.I)))).im with hQ
  have hr0 : 0 < ‖W θ1‖ := norm_pos_iff.mpr (slitPlane_ne_zero (hslit θ1 ⟨hθ1, le_rfl⟩))
  refine ⟨Q, ?_, ?_⟩
  · refine (Complex.abs_im_le_norm _).trans ?_
    exact arc_integral_bound hr0 hr hα hG n
  · -- integral identity
    have hsub : ∀ θ0 ∈ Ioo (0:ℝ) θ1, ∫ θ in θ0..θ1, g θ =
        (∫ θ in θ0..θ1, (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n).im := by
      intro θ0 hθ0
      have hsub : Icc θ0 θ1 ⊆ Ioc 0 θ1 := fun θ hθ => ⟨lt_of_lt_of_le hθ0.1 hθ.1, hθ.2⟩
      have hcont : ContinuousOn (fun θ => (2 / W θ + Γt (W θ)) * W' θ * (1 - W θ ^ 2) ^ n)
          (Icc θ0 θ1) := by
        have hWc : ContinuousOn W (Icc θ0 θ1) := fun θ hθ => (hW θ (hsub hθ)).continuousAt.continuousWithinAt
        have hΓc : ContinuousOn (fun θ => Γt (W θ)) (Icc θ0 θ1) :=
          (hΓ.continuousOn).comp hWc (fun θ hθ => hball θ (hsub hθ))
        have hinv : ContinuousOn (fun θ => 2 / W θ) (Icc θ0 θ1) :=
          continuousOn_const.div hWc (fun θ hθ => slitPlane_ne_zero (hslit θ (hsub hθ)))
        exact ((hinv.add hΓc).mul (hW'.mono hsub)).mul ((continuousOn_const.sub (hWc.pow 2)).pow n)
      rw [im_intervalIntegral (by
        refine ContinuousOn.intervalIntegrable ?_
        rwa [Set.uIcc_of_le hθ0.2.le])]
      refine intervalIntegral.integral_congr (fun θ hθ => ?_)
      rw [Set.uIcc_of_le hθ0.2.le] at hθ
      exact hgW θ (hsub hθ)
    have hlim2 : Tendsto (fun θ0 => ∫ θ in θ0..θ1, g θ) (𝓝[>] 0) (𝓝 (A + Q)) :=
      hlim.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hθ1] with θ0 hθ0
        exact (hsub θ0 hθ0).symm)
    have hcl : Tendsto (fun θ0 => ∫ θ in θ0..θ1, g θ) (𝓝[>] 0) (𝓝 (∫ θ in (0:ℝ)..θ1, g θ)) := by
      have : Continuous (fun θ0 : ℝ => ∫ θ in θ0..θ1, g θ) := by
        have h := intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable (μ := MeasureTheory.volume) a b) θ1
        have e : (fun θ0 : ℝ => ∫ θ in θ0..θ1, g θ) = fun θ0 => -∫ θ in θ1..θ0, g θ := by
          funext θ0; rw [intervalIntegral.integral_symm]
        rw [e]; exact h.neg
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique hcl hlim2

end JeffriesDiceTournaments.Ties
