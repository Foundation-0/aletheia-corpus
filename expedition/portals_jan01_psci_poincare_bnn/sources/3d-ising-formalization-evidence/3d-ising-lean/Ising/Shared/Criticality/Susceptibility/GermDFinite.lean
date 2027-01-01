import Ising.Shared.Criticality.Susceptibility.GermMain
import Ising.Shared.Criticality.Susceptibility.GermFormal

/-!
# D-finiteness of the susceptibility implies D-finiteness of its high-temperature germ

If `χ` is D-finite over `ℂ(v)`, `v = tanh β` (`SusceptibilityDFinite`: a non-zero operator
`a : ℕ →₀ ℂ[X]` annihilates `v ↦ χ(artanh v)` on `(0, tanh β_c)`) and `β_c > 0`, then the SAME
operator annihilates the formal germ `suscGerm` (`suscGerm_isDFinite_of_susceptibilityDFinite`).
Indeed on `(0, min (1/20) (tanh β_c))` the function agrees with the sum of the germ
(`suscGerm_sum_eq`), so the sum of the germ satisfies the differential equation there, and
`suscGerm_formal_of_ode` transfers it to the formal series.

The hypothesis `0 < criticalCoupling` cannot be dropped: for `criticalCoupling = 0` the interval
`(0, tanh β_c)` is empty and `SusceptibilityDFinite` holds vacuously. No analyticity of the
susceptibility on `(0, tanh β_c)` is needed for this step.
-/

open scoped Polynomial Topology

open Filter

namespace Ising3D

/-- `tanh` is positive on `(0, ∞)`. -/
theorem suscGerm_tanh_pos {β : ℝ} (hβ : 0 < β) : 0 < Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hβ) (Real.cosh_pos β)

/-- The complexified germ, written with its real coefficients. -/
theorem suscGerm_map_eq :
    PowerSeries.map (algebraMap ℚ ℂ) suscGerm =
      PowerSeries.mk fun n ↦ ((((PowerSeries.coeff n suscGerm : ℚ) : ℝ)) : ℂ) := by
  ext n
  simp [PowerSeries.coeff_map]

/-- The differential equation of `SusceptibilityDFinite`, transferred to the sum of the germ on
`(0, min (1/20) (tanh β_c))`. -/
theorem suscGerm_ode_sum (a : ℕ →₀ ℂ[X])
    (ha : ∀ v ∈ Set.Ioo 0 (Real.tanh criticalCoupling), (a.sum fun i c ↦
      c.eval (v : ℂ) * ((iteratedDeriv i susceptibilityOfTanh v : ℝ) : ℂ)) = 0) :
    ∀ v ∈ Set.Ioo 0 (min (1 / 20) (Real.tanh criticalCoupling)), (a.sum fun i c ↦
      c.eval (v : ℂ) * ((iteratedDeriv i suscGermSum v : ℝ) : ℂ)) = 0 := by
  intro v hv
  have hv1 : v < 1 / 20 := hv.2.trans_le (min_le_left _ _)
  have hv2 : v < Real.tanh criticalCoupling := hv.2.trans_le (min_le_right _ _)
  have heq : suscGermSum =ᶠ[𝓝 v] susceptibilityOfTanh := by
    filter_upwards [Ioo_mem_nhds hv.1 hv1] with y hy using suscGerm_sum_eq hy.1.le hy.2
  rw [← ha v ⟨hv.1, hv2⟩]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [heq.iteratedDeriv_eq i]

/-- **S7.** If the susceptibility is D-finite over `ℂ(v)`, `v = tanh β`, on `(0, tanh β_c)`, and
`β_c > 0`, then its high-temperature germ `suscGerm` is a D-finite power series (annihilated by
the same operator). -/
theorem suscGerm_isDFinite_of_susceptibilityDFinite (hc : 0 < criticalCoupling)
    (h : SusceptibilityDFinite) : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) suscGerm) := by
  obtain ⟨a, ha0, ha⟩ := h
  refine ⟨a, ha0, ?_⟩
  rw [suscGerm_map_eq]
  exact suscGerm_formal_of_ode suscGermSum _ suscGerm_hasFPowerSeriesAt a
    (min (1 / 20) (Real.tanh criticalCoupling)) (lt_min (by norm_num) (suscGerm_tanh_pos hc))
    (suscGerm_ode_sum a ha)

end Ising3D
