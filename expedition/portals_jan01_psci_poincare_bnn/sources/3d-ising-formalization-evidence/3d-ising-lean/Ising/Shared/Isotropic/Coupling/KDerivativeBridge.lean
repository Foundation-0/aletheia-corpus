import Ising.Shared.Isotropic.Coupling.KDerivatives
import Ising.Shared.Isotropic.Coupling.EnergyKODE

/-!
# From an ODE in `K` for the physical pressure to a formal identity in `x = tanh K`
-/

open scoped Polynomial Topology

namespace Ising3D

/-- A finite sum of geometrically bounded series is geometrically bounded. -/
theorem geomBounded_finset_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hF : ∀ i ∈ s, GeomBounded (F i) R) : GeomBounded (∑ i ∈ s, F i) R :=
  Finset.sum_induction _ (fun T ↦ GeomBounded T R) (fun _ _ hP hQ ↦ geomBounded_add hR hP hQ)
    ⟨0, 0, fun n ↦ by simp⟩ hF

/-- Every `x ∈ (0, tanh ε)` is `tanh K` for some `K ∈ (0, ε)`. -/
theorem exists_tanh_eq_of_lt {ε x : ℝ} (hx0 : 0 < x) (hxε : x < Real.tanh ε) :
    ∃ K : ℝ, 0 < K ∧ K < ε ∧ Real.tanh K = x := by
  have hx1 : x < 1 := hxε.trans (Real.tanh_lt_one ε)
  refine ⟨Real.artanh x, Real.artanh_pos ⟨hx0, hx1⟩, ?_, Real.tanh_artanh ⟨by linarith, hx1⟩⟩
  have h := Real.artanh_lt_artanh (by linarith) (Real.tanh_lt_one ε) hxε
  rwa [Real.artanh_tanh] at h

/-- If the physical pressure satisfies `Σ_i a_i(K) ψ^{(i)}(K) = b(K)` for small `K > 0`, then
`Σ_i a_i(κ) θ^i Ψ = b(κ)` as formal power series in `x = tanh K`. -/
theorem formal_ode_of_isoPressure_ode (a : ℕ →₀ ℂ[X]) (b : ℂ[X])
    (h : ∀ᶠ K : ℝ in 𝓝[>] 0,
      (a.sum fun i c ↦ c.eval (K : ℂ) * ((iteratedDeriv i isoPressure K : ℝ) : ℂ)) =
        b.eval (K : ℂ)) :
    (a.sum fun i c ↦ Polynomial.aeval artanhSeriesC c *
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) =
      Polynomial.aeval artanhSeriesC b := by
  classical
  have hR : (0 : ℝ) ≤ 10 := by norm_num
  have hR1 : (1 : ℝ) ≤ 10 := by norm_num
  have hκ := geomBounded_artanhSeriesC
  have hF : ∀ i, GeomBounded (Polynomial.aeval artanhSeriesC (a i) *
      (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) 10 := fun i ↦
    geomBounded_mul hR (geomBounded_aeval hR1 hκ (a i))
      (geomBounded_iterate_thetaOp_pressureSeriesC i)
  have hB : GeomBounded ((-1 : ℂ) • Polynomial.aeval artanhSeriesC b) 10 :=
    geomBounded_smul _ (geomBounded_aeval hR1 hκ b)
  have hS : GeomBounded (∑ i ∈ a.support, Polynomial.aeval artanhSeriesC (a i) *
      (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) 10 :=
    geomBounded_finset_sum _ _ hR fun i _ ↦ hF i
  have hval : ∀ K : ℝ, Real.tanh K ^ 2 < 1 / 100 →
      seriesSum ((∑ i ∈ a.support, Polynomial.aeval artanhSeriesC (a i) *
          (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) +
          (-1 : ℂ) • Polynomial.aeval artanhSeriesC b) ((Real.tanh K : ℝ) : ℂ) =
        (∑ i ∈ a.support, (a i).eval (K : ℂ) *
          seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC)
            ((Real.tanh K : ℝ) : ℂ)) - b.eval (K : ℂ) := by
    intro K hK
    have hz := norm_tanh_mul_lt hK
    rw [seriesSum_add hR hS hB hz, seriesSum_smul, seriesSum_aeval hR1 hκ b hz,
      seriesSum_artanhSeriesC_tanh K hK, seriesSum_finset_sum _ _ hR hF hz]
    have hterm : ∀ i, seriesSum (Polynomial.aeval artanhSeriesC (a i) *
        (fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC) ((Real.tanh K : ℝ) : ℂ) =
        (a i).eval (K : ℂ) * seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i]
          pressureSeriesC) ((Real.tanh K : ℝ) : ℂ) := fun i ↦ by
      rw [seriesSum_mul hR (geomBounded_aeval hR1 hκ (a i))
        (geomBounded_iterate_thetaOp_pressureSeriesC i) hz, seriesSum_aeval hR1 hκ _ hz,
        seriesSum_artanhSeriesC_tanh K hK]
    simp only [hterm]
    ring
  have hall : ∀ᶠ K : ℝ in 𝓝[>] 0,
      ((a.sum fun i c ↦ c.eval (K : ℂ) * ((iteratedDeriv i isoPressure K : ℝ) : ℂ)) =
        b.eval (K : ℂ)) ∧ Real.tanh K ^ 2 < 1 / 100 ∧
      ∀ i ∈ a.support, ((iteratedDeriv i isoPressure K : ℝ) : ℂ) =
        seriesSum ((fun f : PowerSeries ℂ ↦ thetaOp f)^[i] pressureSeriesC)
          ((Real.tanh K : ℝ) : ℂ) := by
    filter_upwards [h, nhdsWithin_le_nhds eventually_tanh_sq_lt,
      nhdsWithin_le_nhds ((Filter.eventually_all_finset a.support).2
        fun i _ ↦ iteratedDeriv_isoPressure_eq i)] with K h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hδ : 0 < Real.tanh ε := by
    by_contra hle
    have h0 := Real.artanh_nonpos (not_lt.mp hle)
    rw [Real.artanh_tanh] at h0
    exact absurd hε (not_lt.mpr h0)
  have hP0 := eq_zero_of_seriesSum_eq_zero hR (geomBounded_add hR hS hB) (Real.tanh ε) hδ
    fun x hx0 hxδ ↦ by
      obtain ⟨K, hK0, hKε, rfl⟩ := exists_tanh_eq_of_lt hx0 hxδ
      obtain ⟨h1, h2, h3⟩ := hsub ⟨hK0, hKε⟩
      rw [hval K h2, sub_eq_zero, ← h1]
      exact Finset.sum_congr rfl fun i hi ↦ by beta_reduce; rw [h3 i hi]
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ (Polynomial.aeval artanhSeriesC b)]
  exact hP0

end Ising3D
