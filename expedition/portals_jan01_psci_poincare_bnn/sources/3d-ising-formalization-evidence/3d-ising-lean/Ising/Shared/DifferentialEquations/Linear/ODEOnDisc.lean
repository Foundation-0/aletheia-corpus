import Ising.Shared.Analysis.PowerSeries.LeibnizComplex
import Ising.Shared.DifferentialEquations.Linear.ODEOfFormal

/-!
# A formal differential relation holds for the sum of the series on its disc of convergence
-/

open scoped Polynomial ENNReal Topology

namespace Ising3D

/-- The complex Taylor series attached to a power series with rational coefficients. -/
noncomputable def cSeries (P : PowerSeries ℚ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℂ)

/-- If a complex function `g` has the power series `∑ c m zᵐ` at `0`, then
`g^{(m)}(0) = m! · c m`. -/
theorem iteratedDeriv_zero_eq_of_hasFPowerSeriesAt_complex (g : ℂ → ℂ) (c : ℕ → ℂ)
    (hgerm : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ c) 0) (m : ℕ) :
    iteratedDeriv m g 0 = m.factorial * c m := by
  have h := congrArg (fun p ↦ p.coeff m)
    (hgerm.eq_formalMultilinearSeries hgerm.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [h]
  field_simp

/-- A complex function analytic at `x` all of whose iterated derivatives vanish at `x` vanishes
in a neighbourhood of `x`. -/
theorem eventuallyEq_zero_of_iteratedDeriv_eq_zero_complex {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (h : ∀ n, iteratedDeriv n f x = 0) : f =ᶠ[𝓝 x] 0 := by
  have hp := hf.hasFPowerSeriesAt
  simp only [h, zero_div] at hp
  rw [show (fun _ : ℕ ↦ (0 : ℂ)) = 0 from rfl,
    FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hp
  exact hp.eventually_eq_zero

/-- If a differential operator with coefficients in `ℚ[t]` annihilates the formal power series
`P`, then the sum of `P` satisfies the corresponding differential equation at every point of its
open disc of convergence. -/
theorem ode_on_disc_of_formal_annihilator (P : PowerSeries ℚ) (q : ℕ →₀ ℚ[X])
    (hq : (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0)
    (z : ℂ) (hz : (‖z‖₊ : ℝ≥0∞) < (cSeries P).radius) :
    ∑ i ∈ q.support,
      ((q i).map (algebraMap ℚ ℂ)).eval z * iteratedDeriv i (cSeries P).sum z = 0 := by
  have hr : 0 < (cSeries P).radius := pos_of_gt hz
  have hball := (cSeries P).hasFPowerSeriesOnBall hr
  have hg : AnalyticOnNhd ℂ (cSeries P).sum (Metric.eball 0 (cSeries P).radius) :=
    hball.analyticOnNhd
  have hgerm : HasFPowerSeriesAt (cSeries P).sum
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℂ)) 0 :=
    hball.hasFPowerSeriesAt
  have hs : (0 : ℂ) ∈ Metric.eball 0 (cSeries P).radius := Metric.mem_eball_self hr
  have ht : z ∈ Metric.eball (0 : ℂ) (cSeries P).radius := mem_eball_zero_iff.2 hz
  have hgi : ∀ i, AnalyticOnNhd ℂ (iteratedDeriv i (cSeries P).sum)
      (Metric.eball 0 (cSeries P).radius) := fun i ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact hg.iterated_deriv i
  have hterm : ∀ i, AnalyticOnNhd ℂ
      (fun x ↦ ((q i).map (algebraMap ℚ ℂ)).eval x * iteratedDeriv i (cSeries P).sum x)
      (Metric.eball 0 (cSeries P).radius) :=
    fun i ↦ ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)).mul (hgi i)
  have hFan : AnalyticOnNhd ℂ (fun x ↦ ∑ i ∈ q.support,
      ((q i).map (algebraMap ℚ ℂ)).eval x * iteratedDeriv i (cSeries P).sum x)
      (Metric.eball 0 (cSeries P).radius) :=
    Finset.analyticOnNhd_fun_sum _ fun i _ ↦ hterm i
  have hderiv : ∀ n, iteratedDeriv n (fun x ↦ ∑ i ∈ q.support,
      ((q i).map (algebraMap ℚ ℂ)).eval x * iteratedDeriv i (cSeries P).sum x) 0 = 0 := by
    intro n
    have hc := congrArg (PowerSeries.coeff n) hq
    simp only [Finsupp.sum, map_sum, map_zero, coeff_smul_iterate_derivative] at hc
    have hcont : ∀ i ∈ q.support, ContDiffAt ℂ n
        (fun x ↦ ((q i).map (algebraMap ℚ ℂ)).eval x * iteratedDeriv i (cSeries P).sum x) 0 :=
      fun i _ ↦ (hterm i 0 hs).contDiffAt
    rw [iteratedDeriv_fun_sum hcont]
    have key : ∀ i ∈ q.support, iteratedDeriv n
        (fun x ↦ ((q i).map (algebraMap ℚ ℂ)).eval x * iteratedDeriv i (cSeries P).sum x) 0 =
        (n.factorial : ℂ) * ((∑ k ∈ Finset.range (n + 1), (q i).coeff k *
          ((n - k + 1).ascFactorial i * PowerSeries.coeff (n - k + i) P) : ℚ) : ℂ) := by
      intro i _
      rw [iteratedDeriv_eval_mul_iteratedDeriv_complex _ _ _ _ _ (hg 0 hs), Rat.cast_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e1 : (n.choose k : ℂ) * k.factorial * (n - k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      rw [iteratedDeriv_zero_eq_of_hasFPowerSeriesAt_complex _ _ hgerm,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, Polynomial.coeff_map, nsmul_eq_mul,
        ← Nat.factorial_mul_ascFactorial (n - k) i]
      push_cast
      rw [eq_ratCast]
      linear_combination ((q i).coeff k * ((n - k + 1).ascFactorial i : ℂ) *
        ((PowerSeries.coeff (n - k + i) P : ℚ) : ℂ)) * e1
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Rat.cast_sum, hc, Rat.cast_zero, mul_zero]
  exact hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero Metric.isPreconnected_eball hs
    (eventuallyEq_zero_of_iteratedDeriv_eq_zero_complex (hFan 0 hs) hderiv) ht

end Ising3D
