import Ising.Shared.Pressure.LeeYang.LeeYangMeasure
import Ising.Shared.Pressure.LeeYang.CircleMoments
import Ising.Shared.Pressure.LeeYang.LogPotential
import Ising.Shared.Lattice.Graphs.FieldMonotone

/-!
# The Lee–Yang measure form: statement C41 of `Challenge_full.lean`
-/

open Filter Topology

namespace Ising3D

/-- **C41** (Theorem R9-LY (d), measure form): there is a unique symmetric probability measure
`μ_K` on the circle with `∫ cos(nθ) dμ_K = -n b_n(K)`, and
`ψ(K) = 3K + ∫ log|2 sin(θ/2)| dμ_K(θ)`. The circle is the unit circle in `ℂ`, `z = e^{iθ}`:
`cos(nθ) = Re zⁿ`, `|2 sin(θ/2)| = |1 - z|`, and symmetry is invariance under `z ↦ z⁻¹`. -/
theorem leeYang_measure_form (K : ℝ) (hK : 0 ≤ K) :
    ∃ μ : MeasureTheory.Measure Circle,
      (MeasureTheory.IsProbabilityMeasure μ ∧ μ.map (fun z ↦ z⁻¹) = μ ∧
        ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂μ = -(n : ℝ) * mayerCoeff n K) ∧
      isoPressure K = 3 * K + ∫ z : Circle, Real.log ‖1 - (z : ℂ)‖ ∂μ ∧
      ∀ ν : MeasureTheory.Measure Circle,
        (MeasureTheory.IsProbabilityMeasure ν ∧ ν.map (fun z ↦ z⁻¹) = ν ∧
          ∀ n : ℕ, 1 ≤ n → ∫ z : Circle, ((z : ℂ) ^ n).re ∂ν = -(n : ℝ) * mayerCoeff n K) →
        ν = μ := by
  obtain ⟨μ, hprob, hinv, hmom⟩ := exists_leeYang_measure K hK
  have := hprob
  refine ⟨μ, ⟨hprob, hinv, hmom⟩, ?_, fun ν ⟨hνp, hνinv, hνmom⟩ ↦ ?_⟩
  · obtain ⟨-, h0, -, hsum⟩ := mayerCoeff_spec K hK
    have heq : ∀ x : ℝ, 0 < x → x < 1 →
        ∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂μ =
          pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2 := by
      intro x hx0 hx1
      have h1 := hasSum_integral_log_norm_one_sub_mul μ x hx0.le hx1
      have h2 := (hasSum_nat_add_iff' 1).2 (hsum x hx0 hx1)
      simp only [Finset.range_one, Finset.sum_singleton, h0, zero_mul, sub_zero] at h2
      have h1' : HasSum (fun n : ℕ ↦ mayerCoeff (n + 1) K * x ^ (n + 1))
          (∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂μ) := by
        convert h1 using 1
        funext n
        rw [hmom (n + 1) (by omega)]
        push_cast
        field_simp
      exact h1'.unique h2
    have hlog : Tendsto Real.log (𝓝[<] 1) (𝓝 0) := by
      have := (Real.continuousAt_log one_ne_zero).tendsto
      rw [Real.log_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have hev : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < x ∧ x < 1 :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) fun x hx ↦ hx
    have hh : Tendsto (fun x : ℝ ↦ -(Real.log x) / 2) (𝓝[<] 1) (𝓝 0) := by
      simpa using hlog.neg.div_const 2
    have hP : Tendsto (fun x : ℝ ↦ pressure (fun _ ↦ K) (-(Real.log x) / 2)) (𝓝[<] 1)
        (𝓝 (isoPressure K)) := by
      have hup := (tendsto_const_nhds (x := isoPressure K)).add hh
      rw [add_zero] at hup
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [hev] with x hx
        exact isoPressure_le_pressure_field K _
          (by linarith [Real.log_neg hx.1 hx.2])
      · filter_upwards [hev] with x hx
        linarith [pressure_field_sub_le K (-(Real.log x) / 2)
          (by linarith [Real.log_neg hx.1 hx.2])]
    have hlim : Tendsto (fun x : ℝ ↦ ∫ z : Circle, Real.log ‖1 - (x : ℂ) * (z : ℂ)‖ ∂μ)
        (𝓝[<] 1) (𝓝 (isoPressure K - 3 * K)) := by
      have := (hP.sub_const (3 * K)).add (hlog.div_const 2)
      rw [zero_div, add_zero] at this
      refine this.congr' ?_
      filter_upwards [hev] with x hx
      exact (heq x hx.1 hx.2).symm
    linarith [integral_log_norm_one_sub_eq_of_tendsto μ _ hlim]
  · have := hνp
    exact circle_measure_eq_of_re_moments ν μ hνinv hinv fun n hn ↦ by
      rw [hνmom n hn, hmom n hn]

end Ising3D
