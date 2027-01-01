import Ising.Shared.Pressure.Anisotropic.GraphLimit
import Ising.Shared.Pressure.Anisotropic.Boundary
import Ising.Shared.Pressure.Anisotropic.Certificate
import Ising.Shared.Pressure.Anisotropic.Symmetry
import Ising.Shared.Pressure.Anisotropic.Poly

/-!
# The constructive solution of the pressure for arbitrary nonnegative directional couplings

Final file of module ANISO. For couplings `K : Fin 3 → ℝ` with `K i ≥ 0`, `S = K 0 + K 1 + K 2`
and the anisotropic Mayer coefficients `J_n(K) = anisoBS_mayerCoeff n K` (coefficientwise box
limits of `N⁻¹ log Ξ_B`, which exist: `anisoBS_mayerCoeff_spec`), the theorem
`anisoBS_exact_solution` states

* `|J_n(K)| ≤ 1/n`;
* `Ψ(K, h) = S + h + Σ_{n ≥ 1} J_n(K) e^{-2hn}` for every field `h > 0`;
* the bracket `Ψ(K, h) - h ≤ Ψ(K, 0) ≤ Ψ(K, h)`;
* the boundary series `Ψ(K, 0) = S + lim_N Σ_{n ≤ N} J_n(K)` with the explicit error
  `(H_N + log 2) / N`, uniform in the couplings.

This is the anisotropic form of clauses 3–7 of `isingPressure_exact_solution`; the isotropic
clauses are recovered from it (`anisoBS_exact_solution_const`) through
`anisoBS_mayerCoeff_const` and `anisoBS_fieldSeries_const`. `anisoBS_exact_solution_limits`
adds the existence of the coefficients as box limits, and `anisoBS_exact_solution_full` also
their finite cluster-sum formula (the anisotropic form of all seven clauses of
`isingPressure_exact_solution`).

The other results of the module: finite graphs with arbitrary nonnegative edge couplings
(`AnisoBSGraph.lean`: Lee–Yang circle theorem, factorisation, coefficient bound, boundary series
and taper; `AnisoBSGraphLimit.lean`: passage to the limit under coefficient convergence), the
centered taper on the lattice (`AnisoBSBoundary.lean`), the pressure certificate and the Abel
limit (`AnisoBSCertificate.lean`), the permutation symmetry (`AnisoBSSymmetry.lean`), and the
polynomial form `J_n(K) = B_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})`, `B_n ∈ ℚ[x_0, x_1, x_2]`, valid
for all real couplings (`AnisoBSPoly.lean`, through the cluster expansion of
`AnisoBSCluster*.lean`).
-/

open Filter Topology

namespace Ising3D

/-- Consistency with the library: at constant couplings the anisotropic field series is
`fieldPressureSeries`. -/
theorem anisoBS_fieldSeries_const (K h : ℝ) :
    anisoBS_fieldSeries (fun _ ↦ K) h = fieldPressureSeries K h := by
  unfold anisoBS_fieldSeries fieldPressureSeries
  simp only [anisoBS_mayerCoeff_const]
  ring

/-- **Final theorem of the module (anisotropic form of `isingPressure_exact_solution`, clauses
3–7).** -/
theorem anisoBS_exact_solution (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∀ n : ℕ, 1 ≤ n → |anisoBS_mayerCoeff n K| ≤ 1 / n) ∧
    (∀ h : ℝ, 0 < h → pressure K h = anisoBS_fieldSeries K h) ∧
    (∀ h : ℝ, 0 < h →
      anisoBS_fieldSeries K h - h ≤ pressure K 0 ∧ pressure K 0 ≤ anisoBS_fieldSeries K h) ∧
    Tendsto (fun N : ℕ ↦ (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)
      atTop (𝓝 (pressure K 0)) ∧
    ∀ N : ℕ, 1 ≤ N →
      |pressure K 0 - ((K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)| ≤
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  refine ⟨anisoBS_abs_mayerCoeff_le K hK,
    fun h hh ↦ (anisoBS_fieldSeries_eq_pressure K hK h hh).symm,
    anisoBS_fieldSeries_bounds K hK, anisoBS_tendsto_partialSum K hK, fun N hN ↦ ?_⟩
  have h := anisoBS_partialSum_error K hK N hN
  rwa [sub_sub] at h

/-- **The anisotropic solution together with the existence of its coefficients.** For
`K i ≥ 0`: the coefficients `J_n(K)` are genuine box limits of the finite-volume coefficients
`N⁻¹ [zⁿ] log Ξ_B`, and the five clauses of `anisoBS_exact_solution` hold. -/
theorem anisoBS_exact_solution_limits (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∀ n : ℕ, Tendsto (fun L : Fin 3 → ℕ ↦
        anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
        (𝓝 (anisoBS_mayerCoeff n K))) ∧
    (∀ n : ℕ, 1 ≤ n → |anisoBS_mayerCoeff n K| ≤ 1 / n) ∧
    (∀ h : ℝ, 0 < h → pressure K h = anisoBS_fieldSeries K h) ∧
    (∀ h : ℝ, 0 < h →
      anisoBS_fieldSeries K h - h ≤ pressure K 0 ∧ pressure K 0 ≤ anisoBS_fieldSeries K h) ∧
    Tendsto (fun N : ℕ ↦ (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)
      atTop (𝓝 (pressure K 0)) ∧
    ∀ N : ℕ, 1 ≤ N →
      |pressure K 0 - ((K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)| ≤
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N :=
  ⟨anisoBS_tendsto_mayerCoeff K hK, anisoBS_exact_solution K hK⟩

/-- **The anisotropic solution, all seven clauses.** For `K i ≥ 0`: the coefficients `J_n(K)`
are box limits of the finite-volume coefficients; they are the finite sums of the bulk cluster
weights over the normalised clusters of extent less than `n` (this clause holds for all real
couplings, and makes `J_n` a polynomial in `e^{-4K_0}, e^{-4K_1}, e^{-4K_2}` with rational
coefficients, `anisoBS_mayerCoeff_poly`); and the five clauses of `anisoBS_exact_solution`
hold. This is the anisotropic form of `isingPressure_exact_solution`. -/
theorem anisoBS_exact_solution_full (K : Fin 3 → ℝ) (hK : ∀ i, 0 ≤ K i) :
    (∀ n : ℕ, Tendsto (fun L : Fin 3 → ℕ ↦
        anisoBS_gasLogCoeff (box L) K n / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
        (𝓝 (anisoBS_mayerCoeff n K))) ∧
    (∀ n : ℕ, anisoBS_mayerCoeff n K =
      ∑ T ∈ normClusters n, PowerSeries.coeff n (anisoBS_bulkWeight K T)) ∧
    (∀ n : ℕ, 1 ≤ n → |anisoBS_mayerCoeff n K| ≤ 1 / n) ∧
    (∀ h : ℝ, 0 < h → pressure K h = anisoBS_fieldSeries K h) ∧
    (∀ h : ℝ, 0 < h →
      anisoBS_fieldSeries K h - h ≤ pressure K 0 ∧ pressure K 0 ≤ anisoBS_fieldSeries K h) ∧
    Tendsto (fun N : ℕ ↦ (K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)
      atTop (𝓝 (pressure K 0)) ∧
    ∀ N : ℕ, 1 ≤ N →
      |pressure K 0 - ((K 0 + K 1 + K 2) + ∑ n ∈ Finset.Icc 1 N, anisoBS_mayerCoeff n K)| ≤
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N :=
  ⟨anisoBS_tendsto_mayerCoeff K hK, fun n ↦ anisoBS_mayerCoeff_eq_clusterSum n K,
    anisoBS_exact_solution K hK⟩

/-- **The isotropic solution as a special case.** Clauses 3–7 of
`isingPressure_exact_solution`, obtained from the anisotropic theorem at `K 0 = K 1 = K 2`. -/
theorem anisoBS_exact_solution_const (K : ℝ) (hK : 0 ≤ K) :
    (∀ n : ℕ, 1 ≤ n → |mayerCoeff n K| ≤ 1 / n) ∧
    (∀ h : ℝ, 0 < h → pressure (fun _ ↦ K) h = fieldPressureSeries K h) ∧
    (∀ h : ℝ, 0 < h →
      fieldPressureSeries K h - h ≤ isoPressure K ∧ isoPressure K ≤ fieldPressureSeries K h) ∧
    Tendsto (fun N : ℕ ↦ 3 * K + ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K) atTop
      (𝓝 (isoPressure K)) ∧
    ∀ N : ℕ, 1 ≤ N →
      |isoPressure K - (3 * K + ∑ n ∈ Finset.Icc 1 N, mayerCoeff n K)| ≤
        ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  have h := anisoBS_exact_solution (fun _ ↦ K) fun _ ↦ hK
  have e : K + K + K = 3 * K := by ring
  simp only [anisoBS_mayerCoeff_const, anisoBS_fieldSeries_const, e] at h
  exact h

end Ising3D
