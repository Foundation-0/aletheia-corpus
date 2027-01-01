import Ising.Shared.Pressure.Curvature.TorusLimit

/-!
# θ-curvature of the reduced pressure (CURVATURE-LOWER-BOUNDS-v1, θ-part): main file

Final file of the module `curvTheta_`. Write `q_d = tanh² K_d = e^{θ_d}`, `Q = q₀ q₁ q₂` and
`f(θ) = ψ(K(θ)) - log 2 - Σ_d log cosh K_d(θ)` on the open orthant `θ < 0`. The θ-part of the
upstream claim is the Hessian floor `∇²_θ f ⪰ (Q³ / 384) I₃`.

Finite volume (stage files):

* `curvTheta_torus_hessian`: on every even torus `(ℤ/L)³`, `L ≥ 4`, the reduced pressure `f_L`
  of the upstream statement satisfies `∂²_t f_L(θ + t a)|₀ ≥ Q³ |a|² / 384`; in fact
  `≥ Q³ |a|² / 192` (`curvTheta_torus_hessian_strong`, every even `L ≥ 2`);
* `curvTheta_box_hessian`: the same floor `Q³ |a|² / 384` for the reduced pressure of every free
  box with all sides at least `5`.

Thermodynamic limit (this file), in the segment form of `coerc_aniso_convex`, with the
thermodynamic pressure `ψ = pressure · 0` (the limit over free boxes; it is also the limit of
the torus pressures, so `f_L(θ) → f(θ)` along the even tori, `curvTheta_tendsto_torusF_even`):

* `curvTheta_convex_add`: if `θ₀ + t a` stays in the open orthant for `t ∈ [0, T]` and
  `g'' ≥ -Q(θ₀ + t a)³ |a|² / 384` on `(0, T)`, then `t ↦ f(θ₀ + t a) + g(t)` is convex on
  `[0, T]` (variable-coefficient Hessian floor; with `g(t) = Δ(θ₀ + t a)` it is the scoped
  perturbation test of the upstream statement);
* `curvTheta_convex`: if moreover `Q ≥ m ≥ 0` on the segment, then
  `t ↦ f(θ₀ + t a) - (m³ / 384) |a|² t² / 2` is convex on `[0, T]`.

The proof: the Hessian of `N⁻¹ log Σ_{A even} e^{θ · n(A)}` is `N⁻¹ Var(n)`
(`CurvThetaCalc`); conditional variance over the checkerboard plaquettes of one orientation
and parity (`CurvThetaFactor`, `CurvThetaLattice`), the toggle bound `P(p empty), P(p full) ≥
Q² / 16` (`CurvThetaToggle`), and the three orientations (`CurvThetaOrient`); the
high-temperature identity (`CurvThetaHT`); free boxes and tori (`CurvThetaBox`,
`CurvThetaTorus`); the torus limit (`CurvThetaTorusLimit`).
-/

open Filter Topology

namespace Ising3D

/-- **CURVATURE-LOWER-BOUNDS-v1, θ-part, thermodynamic limit (variable coefficient).** If the
segment `θ₀ + t a`, `t ∈ [0, T]`, lies in the open orthant `θ < 0`, and `g` is continuous on
`[0, T]` and twice differentiable on `(0, T)` with `g''(t) ≥ -Q(θ₀ + t a)³ |a|² / 384`, then
`t ↦ f(θ₀ + t a) + g(t)` is convex on `[0, T]`. -/
theorem curvTheta_convex_add (θ₀ a : Fin 3 → ℝ) {T : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, (θ₀ + t • a) d < 0) {g g' g'' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hg' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g (g' t) t)
    (hg'' : ∀ t ∈ Set.Ioo 0 T, HasDerivAt g' (g'' t) t)
    (hb : ∀ t ∈ Set.Ioo 0 T, -(curvTheta_Q (θ₀ + t • a) ^ 3 / 384 * ∑ d, a d ^ 2) ≤ g'' t) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦ curvTheta_f (θ₀ + t • a) + g t := by
  refine curvTheta_convexOn_of_tendsto (l := atTop)
    (F := fun (L : Fin 3 → ℕ) t ↦ curvTheta_boxF L (θ₀ + t • a) + g t) (convex_Icc 0 T) ?_ ?_
  · filter_upwards [eventually_ge_atTop (fun _ : Fin 3 ↦ 5)] with L hL
    exact curvTheta_box_convex L hL θ₀ a hseg hg hg' hg'' hb
  · intro t _
    exact curvTheta_tendsto_boxF.add_const (g t)

/-- **CURVATURE-LOWER-BOUNDS-v1, θ-part, thermodynamic limit (segment form).** If the segment
`θ₀ + t a`, `t ∈ [0, T]`, lies in the open orthant and `0 ≤ m ≤ Q(θ₀ + t a)` on it, then
`t ↦ f(θ₀ + t a) - (m³ / 384) |a|² t² / 2` is convex on `[0, T]`: the θ-Hessian of the
thermodynamic reduced pressure is at least `Q³ I₃ / 384` along segments. -/
theorem curvTheta_convex (θ₀ a : Fin 3 → ℝ) {T m : ℝ}
    (hseg : ∀ t ∈ Set.Icc 0 T, ∀ d, (θ₀ + t • a) d < 0) (hm0 : 0 ≤ m)
    (hm : ∀ t ∈ Set.Icc 0 T, m ≤ curvTheta_Q (θ₀ + t • a)) :
    ConvexOn ℝ (Set.Icc 0 T) fun t ↦
      curvTheta_f (θ₀ + t • a) - m ^ 3 / 384 * (∑ d, a d ^ 2) * t ^ 2 / 2 := by
  set c := m ^ 3 / 384 * ∑ d, a d ^ 2 with hc
  have hd1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ -(c * t ^ 2 / 2)) (-(c * t)) t := fun t ↦ by
    have h := (((hasDerivAt_pow 2 t).const_mul c).div_const 2).neg
    convert h using 1
    push_cast
    ring
  have hd2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ -(c * t)) (-c) t := fun t ↦ by
    have h := (hasDerivAt_id t).const_mul (-c)
    convert h using 1
    · funext y
      simp only [id]
      ring
    · ring
  have hconv := curvTheta_convex_add θ₀ a hseg (g := fun t ↦ -(c * t ^ 2 / 2))
    (g' := fun t ↦ -(c * t)) (g'' := fun _ ↦ -c)
    (continuous_iff_continuousAt.2 fun t ↦ (hd1 t).continuousAt).continuousOn
    (fun t _ ↦ hd1 t) (fun t _ ↦ hd2 t) (fun t ht ↦ by
      have hQm : m ^ 3 ≤ curvTheta_Q (θ₀ + t • a) ^ 3 :=
        pow_le_pow_left₀ hm0 (hm t (Set.Ioo_subset_Icc_self ht)) 3
      have hA : 0 ≤ ∑ d, a d ^ 2 := Finset.sum_nonneg fun d _ ↦ sq_nonneg _
      have h := mul_le_mul_of_nonneg_right hQm hA
      simp only [hc]
      linarith)
  refine hconv.congr fun t _ ↦ ?_
  simp only [hc]
  ring

end Ising3D
