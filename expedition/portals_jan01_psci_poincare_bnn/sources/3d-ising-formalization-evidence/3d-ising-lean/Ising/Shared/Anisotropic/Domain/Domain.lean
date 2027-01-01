import Ising.Shared.Anisotropic.Domain.DomainLimit
import Ising.Shared.Anisotropic.Domain.DomainSlice

/-!
# The common high-temperature domain of the combined manuscript

Statements A3–A7 of the audit skeleton `Skeleton_CombinedGaps.lean` for
`manuscript/ising_obstructions_combined.tex`, Theorem `aniso:main` (analytic clause),
Corollary `aniso:slice` (convergence clause) and Lemma `aniso:analytic` (appendix "A common
high-temperature domain"), copied verbatim and proved.

* `comb_aniso_zeroFree_logBound` (A3): for `|x_a| ≤ 11/100` the even-subgraph polynomial of
  every finite region is nonzero, and the sum of `log Z_Λ^{HT}` at `x` is a logarithm of it of
  modulus at most `(81/1000) |Λ|` (`CombAnisoDomainWalks`, `CombAnisoDomainRoots`,
  `CombAnisoDomainLog`; the manuscript's constant `d = 14641/189000 < 1/10`).
* `comb_aniso_box_tendsto` (A4): locally uniform convergence along cubic boxes; in fact the
  convergence is uniform on the closed polydisc `|x_a| ≤ 11/100` (`CombAnisoDomainLimit`).
* `comb_aniso_holomorphic` (A5): `f(t₁, t₂, t₃)` converges absolutely and is holomorphic on
  `|t_a| < 121/10000` (`CombAnisoDomainSeries`).
* `comb_aniso_pressure_eq` (A6): the physical pressure for `tanh² K_a < 121/10000`.
* `comb_aniso_slice_convergent` (A7): the specialised slice converges to `f(q₀, u, u)`
  (`CombAnisoDomainSlice`).
-/

open scoped PowerSeries Polynomial LaurentSeries
open Filter Topology

namespace Ising3D

noncomputable section

/-- **A3 (Lemma `aniso:analytic`, first part).** For `|x_a| ≤ 11/100` the even-subgraph
polynomial of every finite region `Λ ⊆ ℤ³` (induced bonds) does not vanish, and the branch of its
logarithm at the origin (the sum of the formal series `log Z_Λ^{HT}`) has modulus at most
`(81/1000) |Λ|`. -/
theorem comb_aniso_zeroFree_logBound (Λ : Finset Site) (x : Fin 3 → ℂ)
    (hx : ∀ a, ‖x a‖ ≤ 11 / 100) :
    MvPolynomial.aeval x (htPolynomial Λ) ≠ 0 ∧
      ∃ L : ℂ, HasSum (fun m : Fin 3 →₀ ℕ ↦
          ((MvPowerSeries.coeff m (htLog Λ) : ℚ) : ℂ) * ∏ i, x i ^ m i) L ∧
        Complex.exp L = MvPolynomial.aeval x (htPolynomial Λ) ∧
        ‖L‖ ≤ 81 / 1000 * Λ.card :=
  combD_zeroFree_logBound Λ x hx

/-- **A4 (Lemma `aniso:analytic`, convergence).** Along cubic boxes the normalised logarithms
converge locally uniformly on `|x_a| < 11/100` to the sum of the coefficientwise series
`f(x₁², x₂², x₃²)`. -/
theorem comb_aniso_box_tendsto :
    TendstoLocallyUniformlyOn
      (fun (L : ℕ) (x : Fin 3 → ℂ) ↦ (∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m (htLog (box fun _ ↦ L)) : ℚ) : ℂ) * ∏ i, x i ^ m i) /
          ((L : ℂ) ^ 3))
      (fun x ↦ ∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, (x i ^ 2) ^ m i)
      atTop {x | ∀ a, ‖x a‖ < 11 / 100} :=
  (combD_box_tendstoUniformlyOn.mono fun _ hx a ↦ (hx a).le).tendstoLocallyUniformlyOn

/-- **A5 (Theorem `aniso:main`, analytic clause; Lemma `aniso:analytic`).** The reduced pressure
`f(t₁, t₂, t₃)` converges and is holomorphic on the polydisc `|t_a| < 121/10000`; in particular
`𝓕(q, u) = f(q, u, u)` is holomorphic for `|q|, |u| < 121/10000`. -/
theorem comb_aniso_holomorphic :
    (∀ t : Fin 3 → ℂ, (∀ a, ‖t a‖ < 121 / 10000) →
      Summable fun m : Fin 3 →₀ ℕ ↦
        ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, t i ^ m i) ∧
    AnalyticOnNhd ℂ (fun t : Fin 3 → ℂ ↦ ∑' m : Fin 3 →₀ ℕ,
        ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) * ∏ i, t i ^ m i)
      {t | ∀ a, ‖t a‖ < 121 / 10000} :=
  ⟨fun t ht ↦ (combD_summable_norm_htFreeEnergy t fun d ↦ (ht d).le).of_norm,
    combD_analyticOnNhd_of_summable _ _ fun t ht ↦
      combD_summable_norm_htFreeEnergy t fun d ↦ (ht d).le⟩

/-- **A6 (Lemma `aniso:analytic`, thermodynamic identification).** For couplings with
`tanh² K_a < 121/10000` the physical pressure is `ln 2 - ½ Σ ln(1 - t_a) + f(t)`. -/
theorem comb_aniso_pressure_eq (K : Fin 3 → ℝ) (hK : ∀ a, Real.tanh (K a) ^ 2 < 121 / 10000) :
    pressure K 0 = Real.log 2 - 1 / 2 * ∑ i, Real.log (1 - Real.tanh (K i) ^ 2) +
      ∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℝ) *
        ∏ i, (Real.tanh (K i) ^ 2) ^ m i :=
  combD_pressure_eq K fun a ↦ (hK a).le

/-- **A7 (Corollary `aniso:slice`, convergence clause).** For `|q₀|, |u| < 121/10000` the
specialised series `Σ_n T_n(q₀) uⁿ` converges to the value of the thermodynamic germ
`f(q₀, u, u)`. -/
theorem comb_aniso_slice_convergent (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩))
    (q₀ u : ℂ) (hq₀ : ‖q₀‖ < 121 / 10000) (hu : ‖u‖ < 121 / 10000) :
    HasSum (fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n) * u ^ n)
      (∑' m : Fin 3 →₀ ℕ, ((MvPowerSeries.coeff m htFreeEnergy : ℚ) : ℂ) *
        ∏ i, (![q₀, u, u] i) ^ m i) :=
  combD_slice_convergent T hT q₀ u hq₀ hu

end

end Ising3D
