import Ising.PaperII.Arithmetic.Folding.Boundary
import Ising.PaperII.Pressure.Uniqueness.Main
import Ising.PaperII.Supplements.Sections.ClausesE

set_option autoImplicit false

/-!
# Paper II: exact boundary data on a punctured neighbourhood

The exact-data clause of `thm:boundary-stability` (Section 6, l.270-272): "If near zero there is a
family `U(t)` with `‖U(t)‖ → 0`, `U(t) = R_t(U(t))` and `F(t) = c_t(U(t))`, then `F = f_y` on `𝔻`
and `3K + F(1⁻) = ψ_3D(y, 0)`." `p2S_boundary_stability` asks the three conditions on a full
neighbourhood of `0`, which forces `U(0) = 0` and therefore `U_*(0) = 0`. Here they are asked only
on a punctured neighbourhood, as the paper's "near zero" allows.
-/

open Filter Topology Metric

namespace Ising3D

/-- (Section 6, l.293-294, S6.34) "For exact data `U(t)` lies in `D_X` for all sufficiently small
`|t|`. Uniqueness of the fixed point gives `U(t) = U_*(t)` there", with the exact data given on a
punctured neighbourhood of `0` (`p2Y_exact_data_fixed_point` asks them on a full neighbourhood). -/
theorem p2Z_exact_data_fixed_point_punctured {X : Type*} [NormedAddCommGroup X] {y : ℝ}
    {R : ℂ → X → X} {c : ℂ → X → ℂ} (hD : p2S_BoundaryData y R c) (uStar U : ℂ → X)
    (hStar : ∀ t : ℂ, ‖t‖ ≤ 1 / 32 → ‖uStar t‖ ≤ 1 / 4 ∧ uStar t = R t (uStar t))
    (hU0 : Tendsto (fun t ↦ ‖U t‖) (𝓝[≠] 0) (𝓝 0))
    (hU : ∀ᶠ t in 𝓝[≠] (0 : ℂ), U t = R t (U t)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖U t‖ ≤ 1 / 4 ∧ U t = uStar t := by
  have h1 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖U t‖ < 1 / 4 := hU0.eventually_lt_const (by norm_num)
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < 1 / 32 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 32)] with t ht
    rwa [mem_ball, dist_zero_right] at ht
  filter_upwards [h1, h2, hU] with t ha hb hc
  exact ⟨ha.le, hfScalar_fixed_point_unique (hD.contraction t hb.le) ha.le (hStar t hb.le).1 hc
    (hStar t hb.le).2⟩

/-- **(Section 6, l.270-272, the exact-data clause of `thm:boundary-stability`), with the family
`U(t)` given on a punctured neighbourhood of `0`.** Under (eq:boundary-contraction) and
(eq:boundary-identification), if `F` is holomorphic on the disk and near zero, for `t ≠ 0`,
`‖U(t)‖ → 0`, `U(t) = R_t(U(t))` and `F(t) = c_t(U(t))`, then `F = f_y` on the disk and
the radial limit `ℓ = F(1⁻)` exists with `3K + ℓ = ψ_3D(y, 0)`. The paper's hypothesis
`F(0) = 0` is not needed. -/
theorem p2Z_boundary_exact_punctured {X : Type*} [NormedAddCommGroup X] {y : ℝ} (hy0 : 0 < y)
    (hy1 : y ≤ 1) {R : ℂ → X → X} {c : ℂ → X → ℂ} (hD : p2S_BoundaryData y R c) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 1)) (U : ℂ → X)
    (hU : Tendsto (fun t ↦ ‖U t‖) (𝓝[≠] 0) (𝓝 0)) (hfix : ∀ᶠ t in 𝓝[≠] (0 : ℂ), U t = R t (U t))
    (hFc : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = c t (U t)) :
    Set.EqOn F (p2D_f y) (ball 0 1) ∧
      ∃ ℓ : ℝ, Tendsto (fun x : ℝ ↦ F (x : ℂ)) (𝓝[<] 1) (𝓝 (ℓ : ℂ)) ∧
        3 * p2D_K y + ℓ = p2D_psi y 0 := by
  have H := p2D_pressure_uniqueness.1 y hy0 hy1
  have hfA : AnalyticOnNhd ℂ (p2D_f y) (ball 0 1) := H.1.1
  have hFA : AnalyticOnNhd ℂ F (ball 0 1) := hF.analyticOnNhd isOpen_ball
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖U t‖ ≤ 1 / 4 :=
    hU.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hball : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖t‖ < 1 / 32 := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 32)] with t ht
    rwa [mem_ball, dist_zero_right] at ht
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F t = p2D_f y t := by
    filter_upwards [hsmall, hball, hfix, hFc] with t h1 h2 h3 h4
    rw [h4, hD.physical t h2 (U t) h1 h3]
  have heq : Set.EqOn F (p2D_f y) (ball 0 1) :=
    hFA.eqOn_of_preconnected_of_frequently_eq hfA (convex_ball 0 1).isPreconnected
      (mem_ball_self one_pos) hev.frequently
  refine ⟨heq, p2D_psi y 0 - 3 * p2D_K y, ?_, by ring⟩
  have hlim := (H.2.2 (p2D_f y) hfA.differentiableOn H.2.1).2
  refine hlim.congr' ?_
  have h0 : ∀ᶠ x : ℝ in 𝓝[<] 1, 0 < x :=
    nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [h0, self_mem_nhdsWithin] with x hx hx1
  symm
  apply heq
  rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
  exact hx1

end Ising3D
