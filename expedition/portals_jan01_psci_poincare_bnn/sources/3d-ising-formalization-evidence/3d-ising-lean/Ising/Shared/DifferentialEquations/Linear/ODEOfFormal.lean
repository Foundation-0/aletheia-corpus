import Ising.Shared.Analysis.PowerSeries.IteratedDerivPolyMul

/-!
# A formal differential relation holds for every real-analytic continuation of the series
-/

open scoped Polynomial Topology

namespace Ising3D

/-- If `g` has the power series `∑ c m xᵐ` at `0`, then `g^{(m)}(0) = m! · c m`. -/
theorem iteratedDeriv_zero_eq_of_hasFPowerSeriesAt (g : ℝ → ℝ) (c : ℕ → ℝ)
    (hgerm : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ c) 0) (m : ℕ) :
    iteratedDeriv m g 0 = m.factorial * c m := by
  have h := congrArg (fun p ↦ p.coeff m)
    (hgerm.eq_formalMultilinearSeries hgerm.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h
  rw [h]
  field_simp

/-- A real function analytic at `x` all of whose iterated derivatives vanish at `x` vanishes
in a neighbourhood of `x`. -/
theorem eventuallyEq_zero_of_iteratedDeriv_eq_zero {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (h : ∀ n, iteratedDeriv n f x = 0) : f =ᶠ[𝓝 x] 0 := by
  have hp := hf.hasFPowerSeriesAt
  simp only [h, zero_div] at hp
  rw [show (fun _ : ℕ ↦ (0 : ℝ)) = 0 from rfl,
    FormalMultilinearSeries.ofScalars_series_eq_zero_of_scalar_zero] at hp
  exact hp.eventually_eq_zero

/-- The `n`-th coefficient of `c · Dⁱ P` for a polynomial `c` and a formal power series `P`,
where `D` is the formal derivative. -/
theorem coeff_smul_iterate_derivative (c : ℚ[X]) (P : PowerSeries ℚ) (i n : ℕ) :
    PowerSeries.coeff n (c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) =
      ∑ k ∈ Finset.range (n + 1),
        c.coeff k * ((n - k + 1).ascFactorial i * PowerSeries.coeff (n - k + i) P) := by
  rw [Algebra.smul_def, PowerSeries.algebraMap_apply', PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a _ * PowerSeries.coeff b _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Algebra.algebraMap_self, RingHom.id_apply]
  exact congrArg _ (PowerSeries.coeff_iterate_derivative P i (n - k))

/-- If a differential operator with coefficients in `ℚ[t]` annihilates the formal power series
`P`, and `g` is analytic near `[0, s)` with Taylor series `P` at `0`, then `g` satisfies the
corresponding differential equation on all of `[0, s)`. -/
theorem ode_of_formal_annihilator (P : PowerSeries ℚ) (q : ℕ →₀ ℚ[X])
    (hq : (q.sum fun i c ↦ c • (fun H : PowerSeries ℚ ↦ PowerSeries.derivative H)^[i] P) = 0)
    (g : ℝ → ℝ) (s : ℝ) (hg : AnalyticOnNhd ℝ g (Set.Ico 0 s))
    (hgerm : HasFPowerSeriesAt g
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ ((PowerSeries.coeff n P : ℚ) : ℝ)) 0) :
    ∀ t ∈ Set.Ico 0 s,
      ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval t * iteratedDeriv i g t = 0 := by
  intro t ht
  have hs : (0 : ℝ) ∈ Set.Ico 0 s := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hgi : ∀ i, AnalyticOnNhd ℝ (iteratedDeriv i g) (Set.Ico 0 s) := fun i ↦ by
    rw [iteratedDeriv_eq_iterate]
    exact hg.iterated_deriv i
  have hterm : ∀ i, AnalyticOnNhd ℝ
      (fun x ↦ ((q i).map (algebraMap ℚ ℝ)).eval x * iteratedDeriv i g x) (Set.Ico 0 s) :=
    fun i ↦ ((AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)).mul (hgi i)
  have hFan : AnalyticOnNhd ℝ
      (fun x ↦ ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval x * iteratedDeriv i g x)
      (Set.Ico 0 s) :=
    Finset.analyticOnNhd_fun_sum _ fun i _ ↦ hterm i
  have hderiv : ∀ n, iteratedDeriv n
      (fun x ↦ ∑ i ∈ q.support, ((q i).map (algebraMap ℚ ℝ)).eval x * iteratedDeriv i g x)
      0 = 0 := by
    intro n
    have hc := congrArg (PowerSeries.coeff n) hq
    simp only [Finsupp.sum, map_sum, map_zero, coeff_smul_iterate_derivative] at hc
    have hcont : ∀ i ∈ q.support, ContDiffAt ℝ n
        (fun x ↦ ((q i).map (algebraMap ℚ ℝ)).eval x * iteratedDeriv i g x) 0 :=
      fun i _ ↦ (hterm i 0 hs).contDiffAt
    rw [iteratedDeriv_fun_sum hcont]
    have key : ∀ i ∈ q.support, iteratedDeriv n
        (fun x ↦ ((q i).map (algebraMap ℚ ℝ)).eval x * iteratedDeriv i g x) 0 =
        (n.factorial : ℝ) * ((∑ k ∈ Finset.range (n + 1), (q i).coeff k *
          ((n - k + 1).ascFactorial i * PowerSeries.coeff (n - k + i) P) : ℚ) : ℝ) := by
      intro i _
      rw [iteratedDeriv_eval_mul_iteratedDeriv _ _ _ _ _ (hg 0 hs), Rat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e1 : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
      rw [iteratedDeriv_zero_eq_of_hasFPowerSeriesAt g _ hgerm,
        ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        Nat.descFactorial_self, Polynomial.coeff_map, nsmul_eq_mul,
        ← Nat.factorial_mul_ascFactorial (n - k) i]
      push_cast
      rw [eq_ratCast]
      linear_combination ((q i).coeff k * ((n - k + 1).ascFactorial i : ℝ) *
        ((PowerSeries.coeff (n - k + i) P : ℚ) : ℝ)) * e1
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, ← Rat.cast_sum, hc, Rat.cast_zero, mul_zero]
  exact hFan.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_Ico 0 s).isPreconnected hs
    (eventuallyEq_zero_of_iteratedDeriv_eq_zero (hFan 0 hs) hderiv) ht

end Ising3D
