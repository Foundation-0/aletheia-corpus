import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Topology Real Set
noncomputable section
namespace SteadyTargets

/- Companion to the event and probability notes. The analytic input
   estimates and the classical box fixed point theorem are explicit
   hypotheses. No Navier--Stokes steps are hidden in definitions. -/

/-- A fixed spatial and temporal observation at each increasingly fine scale
    only has to persist locally to make the terminal coordinates continuous. -/
theorem continuous_event {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (event : X → Y) (x : X) (centres : ℕ → Y) (r : ℕ → ℝ)
    (decay : Tendsto r atTop (𝓝 0))
    (persists : ∀ n, ∀ᶠ y in 𝓝 x, dist (event y) (centres n) ≤ r n) :
    ContinuousAt event x := by
  change Tendsto event (𝓝 x) (𝓝 (event x))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨n, hn⟩ := (decay.eventually (gt_mem_nhds (half_pos hε))).exists
  have hx := (persists n).self_of_nhds
  filter_upwards [persists n] with y hy
  have ht := dist_triangle_right (event y) (event x) (centres n)
  change r n < ε / 2 at hn
  linarith

theorem clip_zero {l u x d : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (left : x = l → d < 0) (right : x = u → 0 < d)
    (fixed : min u (max l (x - d)) = x) : d = 0 := by
  rcases lt_trichotomy d 0 with h | h | h
  · have hx : x < u := lt_of_le_of_ne hu (fun e => (not_lt.mpr h.le) (right e))
    have key : x < min u (max l (x - d)) :=
      lt_min hx (lt_of_lt_of_le (by linarith : x < x - d) (le_max_right _ _))
    exact (ne_of_lt key fixed.symm).elim
  · exact h
  · have hx : l < x := lt_of_le_of_ne hl (fun e => (not_lt.mpr h.le) (left e.symm))
    have key : min u (max l (x - d)) < x :=
      lt_of_le_of_lt (min_le_right _ _) (max_lt hx (by linarith))
    exact (ne_of_lt key fixed).elim

variable {ι : Type*}

abbrev Box (lo hi : ι → ℝ) :=
  {x : ι → ℝ // ∀ i, lo i ≤ x i ∧ x i ≤ hi i}

/-- Apply in finite dimension with the usual Brouwer theorem on the rectangle.
    F lists the errors of all desired sites and times in a single vector. -/
theorem simultaneous_targets (lo hi : ι → ℝ) (order : ∀ i, lo i ≤ hi i)
    (F : Box lo hi → ι → ℝ) (cont : Continuous F)
    (lower : ∀ x i, x.val i = lo i → F x i < 0)
    (upper : ∀ x i, x.val i = hi i → 0 < F x i)
    (brouwer : ∀ f : Box lo hi → Box lo hi, Continuous f → ∃ x, f x = x) :
    ∃ x, ∀ i, F x i = 0 := by
  let g : Box lo hi → ι → ℝ :=
    fun x i => min (hi i) (max (lo i) (x.val i - F x i))
  have hg : Continuous g := by
    refine continuous_pi (fun i => ?_)
    have hxi : Continuous (fun x : Box lo hi => x.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hfi : Continuous (fun x => F x i) := (continuous_apply i).comp cont
    exact continuous_const.min (continuous_const.max (hxi.sub hfi))
  have mem : ∀ x i, lo i ≤ g x i ∧ g x i ≤ hi i :=
    fun _ i => ⟨le_min (order i) (le_max_left _ _), min_le_left _ _⟩
  obtain ⟨x, hx⟩ := brouwer (fun x => ⟨g x, mem x⟩) (hg.subtype_mk mem)
  refine ⟨x, fun i => clip_zero (x.property i).1 (x.property i).2
    (lower x i) (upper x i) ?_⟩
  exact congrArg (fun y : Box lo hi => y.val i) hx

/-- Diverging time cost between two fixed multiples of h^(-3/2)
    gives the claimed iterated logarithm limit at short times. -/
theorem log_probability_exponent (P : ℝ → ℝ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      exp (-(C * h⁻¹ ^ (3/2 : ℝ))) ≤ P h ∧
        P h ≤ exp (-(c * h⁻¹ ^ (3/2 : ℝ)))) :
    Tendsto (fun h => log (-log (P h)) / log h⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 (3/2)) := by
  have hi : Tendsto (fun h : ℝ => h⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hl : Tendsto (fun h : ℝ => log h⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp hi
  have aux (d : ℝ) :
      Tendsto (fun h : ℝ => log d / log h⁻¹ + 3/2) (𝓝[>] 0) (𝓝 (3/2)) := by
    simpa only [zero_add] using (hl.const_div_atTop (log d)).add_const (3/2)
  have squeeze : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      log c / log h⁻¹ + 3/2 ≤ log (-log (P h)) / log h⁻¹ ∧
      log (-log (P h)) / log h⁻¹ ≤ log C / log h⁻¹ + 3/2 := by
    filter_upwards [bounds, hi.eventually (eventually_gt_atTop 1)] with h hh hh1
    change 1 < h⁻¹ at hh1
    have ht := Real.log_pos hh1
    have hp := lt_of_lt_of_le (exp_pos _) hh.1
    have hlo := (Real.log_le_iff_le_exp hp).mpr hh.2
    have hhi := (Real.le_log_iff_exp_le hp).mpr hh.1
    have hi0 : 0 < h⁻¹ := lt_trans zero_lt_one hh1
    have pp : 0 < h⁻¹ ^ (3/2 : ℝ) := Real.rpow_pos_of_pos hi0 _
    have left : c * h⁻¹ ^ (3/2 : ℝ) ≤ -log (P h) := by linarith
    have right : -log (P h) ≤ C * h⁻¹ ^ (3/2 : ℝ) := by linarith
    have a := Real.log_le_log (mul_pos hc pp) left
    have b := Real.log_le_log (lt_of_lt_of_le (mul_pos hc pp) left) right
    rw [Real.log_mul hc.ne' pp.ne', Real.log_rpow hi0] at a
    rw [Real.log_mul hC.ne' pp.ne', Real.log_rpow hi0] at b
    constructor
    · rw [le_div_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      exact a
    · rw [div_le_iff₀ ht, add_mul, div_mul_cancel₀ _ ht.ne']
      exact b
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (aux c) (aux C)
    (squeeze.mono (fun _ h => h.1)) (squeeze.mono (fun _ h => h.2))

#print axioms continuous_event
#print axioms clip_zero
#print axioms simultaneous_targets
#print axioms log_probability_exponent
end SteadyTargets
