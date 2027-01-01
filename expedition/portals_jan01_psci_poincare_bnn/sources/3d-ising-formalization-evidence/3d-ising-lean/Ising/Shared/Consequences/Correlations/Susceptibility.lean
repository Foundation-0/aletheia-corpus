import Ising.Shared.Criticality.Susceptibility.Critical
import Ising.Shared.Criticality.Susceptibility.GermDFinite
import Ising.Shared.Consequences.Correlations.TShell

/-!
# A D-finite susceptibility forces an algebraic critical point: statement C31

The susceptibility `χ`, as a function of `v = tanh β`, is analytic on `(0, v_c)`
(`SuscCritical.lean`), has a germ at `v = 0` with integer coefficients (`SuscGermMain.lean`) and
is unbounded at `v_c`. If it satisfies a linear differential equation with polynomial
coefficients on `(0, v_c)`, the germ series is D-finite (`SuscGermDFinite.lean`), and a D-finite
series with rational coefficients cannot have its first singularity at a transcendental point
(`TranscendentalSingularity.lean`). Hence `v_c = tanh β_c` is algebraic.
-/

namespace Ising3D

/-- If the susceptibility is D-finite over `ℂ(v)` and `β_c > 0`, then `tanh β_c` is algebraic. -/
theorem isAlgebraic_tanh_criticalCoupling_of_susceptibilityDFinite (h : SusceptibilityDFinite)
    (hc : 0 < criticalCoupling) : IsAlgebraic ℚ (Real.tanh criticalCoupling) := by
  by_contra hs
  obtain ⟨g, hg, hgerm, hgeq⟩ := suscGerm_exists_continuation susceptibilityOfTanh_analyticOnNhd
  exact not_isDFinite_of_transcendental_singularity suscGerm _ (suscGerm_tanh_pos hc) hs g hg
    hgerm (susceptibilityOfTanh_no_analytic_extension hc fun v hv ↦ hgeq (Set.mem_Ici.mpr hv.1.le))
    (suscGerm_isDFinite_of_susceptibilityDFinite hc h)

/-- `e^{2β} = (1 + tanh β) / (1 - tanh β)`. -/
theorem exp_two_mul_eq_tanh_ratio (β : ℝ) :
    Real.exp (2 * β) = (1 + Real.tanh β) / (1 - Real.tanh β) := by
  have hc : 0 < Real.cosh β := Real.cosh_pos β
  have h1 : 1 + Real.tanh β = Real.exp β / Real.cosh β := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_add_sinh]
    field_simp
  have h2 : 1 - Real.tanh β = Real.exp (-β) / Real.cosh β := by
    rw [Real.tanh_eq_sinh_div_cosh, ← Real.cosh_sub_sinh]
    field_simp
  rw [h1, h2, div_div_div_cancel_right₀ hc.ne', Real.exp_neg, div_inv_eq_mul, ← Real.exp_add]
  ring_nf

/-- **C31** (Theorem W1 (a)): if `χ` is D-finite over `ℂ(v)`, then `v_c = tanh K_c` is
algebraic, so `tanh² K_c` and `e^{2 K_c}` are algebraic. -/
theorem susceptibility_dfinite_critical_algebraic (h : SusceptibilityDFinite) :
    IsAlgebraic ℚ (Real.tanh criticalCoupling) ∧ IsAlgebraic ℚ criticalT ∧
      IsAlgebraic ℚ (Real.exp (2 * criticalCoupling)) := by
  have hv : IsAlgebraic ℚ (Real.tanh criticalCoupling) := by
    rcases criticalCoupling_nonneg.eq_or_lt with h0 | hc
    · rw [← h0, Real.tanh_zero]
      exact isAlgebraic_zero
    · exact isAlgebraic_tanh_criticalCoupling_of_susceptibilityDFinite h hc
  refine ⟨hv, hv.pow 2, ?_⟩
  rw [exp_two_mul_eq_tanh_ratio]
  exact (isAlgebraic_one.add hv).mul (isAlgebraic_one.sub hv).inv

end Ising3D
