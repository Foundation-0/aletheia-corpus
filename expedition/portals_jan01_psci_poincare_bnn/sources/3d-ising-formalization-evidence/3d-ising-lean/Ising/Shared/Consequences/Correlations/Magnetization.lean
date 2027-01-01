import Ising.Shared.Criticality.Magnetization.MagAssemblyGerm
import Ising.Shared.Criticality.Magnetization.MagAssemblyDFinite
import Ising.Shared.Criticality.Magnetization.MagAssemblyExponent
import Ising.Shared.DifferentialEquations.AndreChudnovskyKatz.IsingMinimal
import Ising.Shared.DifferentialEquations.Frobenius.Asymp

/-!
# A D-finite magnetization: algebraic critical activity, rational exponent `≤ 1/2` (C34)

Let `M` be the spontaneous magnetization of the nearest-neighbour Ising model on `ℤ³` in the
low-temperature variable `u = e^{-4β}`, and `u_c = e^{-4β_c}`. Assume that `g` is real-analytic
near `[0, u_c)` and equals `M` on `(0, u_c)`, and that a non-zero differential operator with
coefficients in `ℂ[u]` annihilates `M` on `(0, u_c)`. The proof assembles:

* `magAssembly_exists_germ` (from the integrality of the low-temperature germ,
  `magGerm_exists`): the Taylor series `P` of `g` at `0` is a G-series with integer
  coefficients;
* `magAssembly_isDFinite_of_ode`: `P` is a D-finite power series;
* `ack_ising_hasRationalLocalExpansion` (André–Chudnovsky–Katz and the local theory at a
  regular singular point): `g`, hence `M`, has a local expansion with rational exponents to the
  left of `u_c`;
* `magAssembly_no_analytic_extension` (continuity of `M` at the critical point and the
  mean-field bound `M(β)² ≥ 1 - β_c / β`, `spontaneousMagnetization_sq_ge`): `g` cannot be
  continued analytically through `u_c`, so by
  `not_isDFinite_of_transcendental_singularity` the point `u_c` is algebraic;
* `frob_tendsto_log_div_log`, `magAssembly_tendsto_log_div_log_exp` and
  `magAssembly_le_half_of_tendsto`: the limit of `log M(β) / log (β - β_c)` as `β ↓ β_c` exists,
  is rational and is at most `1/2`.
-/

open Filter Topology

open scoped Polynomial

namespace Ising3D

/-- **C34** (companion W2, conditional on LT-cont). Reading: LT-cont says that `M`, as a
function of `u = e^{-4β}`, extends analytically to a neighbourhood of `[0, u_c)`,
`u_c = e^{-4K_c}` (so the low-temperature series is its germ at `0`), and D-finiteness is over
`ℂ(u)` on `(0, u_c)`. Then `e^{-4K_c}` is algebraic, the physical branch has a local expansion
with rational exponents at `u_c`, and the magnetization exponent exists, is rational and is
`≤ 1/2`. -/
theorem magnetization_dfinite_companion (g : ℝ → ℝ)
    (hg : AnalyticOnNhd ℝ g (Set.Ico 0 (Real.exp (-4 * criticalCoupling))))
    (hgM : ∀ u ∈ Set.Ioo 0 (Real.exp (-4 * criticalCoupling)), g u = magnetizationOfActivity u)
    (hD : ∃ a : ℕ →₀ ℂ[X], a ≠ 0 ∧ ∀ u ∈ Set.Ioo 0 (Real.exp (-4 * criticalCoupling)),
      (a.sum fun i c ↦
        c.eval (u : ℂ) * ((iteratedDeriv i magnetizationOfActivity u : ℝ) : ℂ)) = 0) :
    IsAlgebraic ℚ (Real.exp (-4 * criticalCoupling)) ∧
      HasRationalLocalExpansion magnetizationOfActivity (Real.exp (-4 * criticalCoupling)) ∧
      ∃ b : ℚ, b ≤ 1 / 2 ∧
        Tendsto (fun β : ℝ ↦
            Real.log (spontaneousMagnetization β) / Real.log (β - criticalCoupling))
          (𝓝[>] criticalCoupling) (𝓝 (b : ℝ)) := by
  have huc : 0 < Real.exp (-4 * criticalCoupling) := Real.exp_pos _
  obtain ⟨P, hP, hgerm⟩ := magAssembly_exists_germ g hg hgM
  have hDP : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) P) :=
    magAssembly_isDFinite_of_ode P g magnetizationOfActivity _ huc hgerm hgM hD
  have hexp : HasRationalLocalExpansion magnetizationOfActivity
      (Real.exp (-4 * criticalCoupling)) := by
    refine ack_ising_hasRationalLocalExpansion_congr ?_
      (ack_ising_hasRationalLocalExpansion P hP hDP _ huc g hg hgerm)
    filter_upwards [Ioo_mem_nhdsLT huc] with u hu using (hgM u hu).symm
  refine ⟨?_, hexp, ?_⟩
  · by_contra hs
    exact not_isDFinite_of_transcendental_singularity P _ huc hs g hg hgerm
      (magAssembly_no_analytic_extension g hgM) hDP
  · obtain ⟨μ, hμ⟩ := frob_tendsto_log_div_log _ _ hexp
    have h1 := magAssembly_tendsto_log_div_log_exp hμ
    simp only [magAssembly_activity_exp, neg_neg] at h1
    have h2 : ((μ : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by
      push_cast
      exact magAssembly_le_half_of_tendsto h1
    exact ⟨μ, Rat.cast_le.1 h2, h1⟩

end Ising3D
