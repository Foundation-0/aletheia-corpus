import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three estimates in the large viscosity argument

The local pressure and Stokes estimates and the estimates on the
bilinear map are inputs from the paper.  Here we carry out the
absorption, the borderline time integral, and the contraction step.
-/

noncomputable section
open MeasureTheory Real Set Filter
open scoped NNReal Topology
namespace GlobalBounds

/-- E is the combined radius-R patch norm. The coefficients a and b absorb
the constants multiplying R⁻¹ and R⁻¹ᐟ² in the rotated energy test. -/
theorem local_absorption (E D C a b : ℝ) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hb : 0 ≤ b) (small : a + b ≤ 1/2)
    (energy : E^2 ≤ C*D*E + a*E^2 + b*(E+D)*E) :
    E ≤ 2*(C+b)*D := by
  rcases hE.eq_or_lt with he|he
  · rw [← he]
    positivity
  apply le_of_mul_le_mul_right _ he
  linarith only [energy, mul_le_mul_of_nonneg_right small (sq_nonneg E)]

set_option maxHeartbeats 600000 in
/-- Before capping the diffusion radius at L, evaluate the exact integral
in estimate (27) of the large-viscosity manuscript. -/
theorem critical_integral (T l : ℝ) (hT : 0 ≤ T) :
    (∫ t : ℝ in (0 : ℝ)..T, (√(1+t))⁻¹ ^ 2 * ((√(1+t))⁻¹ + l)) =
    2 * (1 - (√(1+T))⁻¹ + l * Real.log (√(1+T))) := by
  let r : ℝ → ℝ := fun t => √(1+t)
  have pos (t) (ht : t ∈ uIcc 0 T) : 0 < 1 + t := by
    rw [uIcc_of_le hT] at ht
    linarith [ht.1]
  have hr (t) (ht : t ∈ uIcc 0 T) : 0 < r t :=
    Real.sqrt_pos.mpr (pos t ht)
  let g : ℝ → ℝ := fun t => (r t)⁻¹ ^ 2 * ((r t)⁻¹ + l)
  let F : ℝ → ℝ := fun t => 2 * (l * Real.log (r t) - (r t)⁻¹)
  have der (t) (ht : t ∈ uIcc 0 T) : HasDerivAt F (g t) t := by
    have dr : HasDerivAt r (1/(2*r t)) t :=
      ((hasDerivAt_id' t).const_add (1:ℝ)).sqrt (pos t ht).ne'
    have hn := (hr t ht).ne'
    have H := (((dr.log hn).const_mul l).sub (dr.inv hn)).const_mul 2
    convert H using 1
    dsimp [g]
    field_simp
    ring
  have hc : ContinuousOn g (uIcc 0 T) := by
    have ci : ContinuousOn (fun t => (r t)⁻¹) (uIcc 0 T) :=
      (show Continuous r from (continuous_const.add continuous_id').sqrt).continuousOn.inv₀
        fun t ht => (hr t ht).ne'
    exact (ci.pow 2).mul (ci.add continuousOn_const)
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt der (hc.intervalIntegrable)
  change (∫ t : ℝ in (0 : ℝ)..T, g t) = _
  rw [hi]
  simp only [F, r, add_zero, Real.sqrt_one, inv_one, Real.log_one]
  ring

theorem critical_bound (T l C : ℝ) (hT : 0 ≤ T)
    (hlog : l * Real.log (√(1+T)) ≤ C) :
    (∫ t : ℝ in (0 : ℝ)..T, (√(1+t))⁻¹ ^ 2 * ((√(1+t))⁻¹ + l)) ≤ 2 * (1+C) := by
  rw [critical_integral _ _ hT]
  linarith [show 0 ≤ (√(1+T))⁻¹ by positivity]

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- Two versions of the same argument apply, first to the correction,
then to the whole path after one diffusion time. -/
theorem ball_contraction (F : E → E) (r : ℝ) (hr : 0 ≤ r) (h0 : ‖F 0‖ ≤ r/2)
    (lip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ‖x-y‖/2) :
    ∃! x, ‖x‖ ≤ r ∧ F x = x := by
  let s := Metric.closedBall (0:E) r
  have mem (x : E) : x ∈ s ↔ ‖x‖ ≤ r := by
    simp [s, Metric.mem_closedBall, dist_zero_right]
  have hmem : (0:E) ∈ s := (mem 0).mpr (by simpa only [norm_zero] using hr)
  have hs : MapsTo F s s := by
    intro x hx
    have hw := (mem x).mp hx
    have h := lip x 0 hw ((mem 0).mp hmem)
    rw [sub_zero] at h
    apply (mem _).mpr
    have ht := norm_add_le (F x-F 0) (F 0)
    rw [sub_add_cancel] at ht
    linarith
  have hc : ContractingWith (1/2 : ℝ≥0) (hs.restrict F s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith [lip x.val y.val ((mem _).mp x.property) ((mem _).mp y.property)]
  have complete : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' complete hs hc hmem
    (edist_ne_top _ _)
  refine ⟨x,⟨(mem x).mp hx,hfix⟩,?_⟩
  rintro y ⟨hy, hfy⟩
  have h := lip y x hy ((mem _).mp hx)
  change F x = x at hfix
  rw [hfy, hfix] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

/-- The needed difference inequality for the quadratic solution map
comes from the three bilinear bounds of Proposition 5.1. -/
theorem nonlinear_correction (F : E → E) (C a : ℝ)
    (hC : 0 ≤ C)
    (small : C*a + 4*C^2*a^2 < 1/2)
    (h0 : ‖F 0‖ ≤ C*a^2)
    (lip : ∀ x y, ‖F x - F y‖ ≤ (C*a+C*(‖x‖+‖y‖))*‖x-y‖) :
    ∃! x, ‖x‖ ≤ 2*C*a^2 ∧ F x = x := by
  apply ball_contraction F (2*C*a^2) (by positivity) (by linarith)
  intro x y hx hy
  have h : C*a+C*(‖x‖+‖y‖) ≤ 1/2 := by
    linarith only [small, mul_le_mul_of_nonneg_left (add_le_add hx hy) hC]
  have hh := mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))
  linarith only [lip x y, hh]

#print axioms local_absorption
#print axioms critical_integral
#print axioms critical_bound
#print axioms ball_contraction
#print axioms nonlinear_correction
end GlobalBounds
