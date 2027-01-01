import Ising.PaperII.ClosedForms.Parameters.Generic
import Ising.Shared.Anisotropic.Poles.TransversePole
import Ising.Shared.Arithmetic.Transcendence.Hermite
import Ising.Shared.LowTemperature.Expansion.Corollary
import Ising.Shared.LowTemperature.Extensions.Slice
import Ising.Shared.ClosedForms.Criteria.ClosedFormNoGo

/-!
# The no-go theorem, stage A3: one-variable slices with one parameter frozen

Freezing one parameter of a two-parameter family at a constant value is not a monomial
substitution, so the exclusions for the two-parameter families say nothing about the resulting
one-variable series. The library proves that the following slices satisfy no algebraic
differential equation when the frozen value is transcendental over `ℚ`; by the criterion of
stage A1 (Onsager type implies D-finite implies an algebraic differential equation) none of them
is of Onsager type.

1. **High temperature, longitudinal coupling frozen.** `noGoA_transverseSlice q₀ =
   Σ_n T_n(q₀) uⁿ`, the reduced pressure `F(q₀, u) = f(q₀, u, u)` of the model with
   `K_1 = K_2 = K_⊥`, as a series in `u = tanh² K_⊥` at the fixed value `tanh² K_0 = q₀`
   (`T_n` is a rational function of `q`; `noGoA_transverseSlice_eq`). Not of Onsager type in
   `u` (`noGoA_transverseSlice_not_onsagerType`), nor in `s = tanh K_⊥`
   (`noGoA_transverseSlice_not_onsagerType_sq`), nor after adding the elementary part: the full
   pressure `ln 2 - ½ ln(1 - q₀) - ln(1 - s²) + F(q₀, s²)` is the case `c = ln 2 - ½ ln(1 - q₀)`,
   `μ = -1` of `noGoA_transverseSlice_pressure_not_onsagerType`. The coupling `K_0 = 1/10` is
   an explicit instance (`noGoA_transverseSlice_tanh_not_onsagerType`: `tanh²(1/10)` is
   transcendental).
2. **Low temperature, longitudinal coupling frozen.** `lowTC_slice Q₀`, the reduced pressure of
   the plus-boundary model with `K_y = K_z = K_⊥` as a series in `u = e^{-4K_⊥}` at the fixed
   value `e^{-4K_x} = Q₀`, and the slice of the normalised partition function per site `exp f`
   (`noGoA_lowTSlice_not_onsagerType`, `noGoA_lowTPartitionSlice_not_onsagerType`, and the
   forms in `e^{-2K_⊥}`). For `|Q₀| < e^{-24}` the slice series sums to the analytic reduced
   pressure (`noGoA_lowTSlice_hasSum`). The full low-temperature pressure
   `-¼ ln q - ½ ln u + F` is not a power series at `u = 0` (it contains `ln u`), so the
   statement is made for the reduced pressure only.
3. **Field frozen.** `isoFld_slice μ₀`, the reduced pressure of the isotropic model on `ℤ³` in
   a field as a series in `w = e^{-4K}` at the fixed field value `e^{-2h} = μ₀`
   (`noGoA_isoFldSlice_not_onsagerType`), and `planeFld_slice μ₀`, the same for the square
   lattice (`noGoA_planeFldSlice_not_onsagerType`); also in the variable `e^{-2K}`.

Not covered: algebraic values of the frozen parameter. The zero-field value `μ₀ = 1` of item 3
is algebraic; in dimension two the model has Onsager's closed form there.
-/

set_option autoImplicit false

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

/-! ## High temperature: the longitudinal coupling frozen -/

/-- The transverse slice `F(q₀, u) = Σ_n T_n(q₀) uⁿ` of the equal-transverse reduced pressure
`F(q, u) = f(q, u, u)` at `q = q₀`: the coefficient of `uⁿ` is the value at `q₀` of the rational
function `transRat n (2n)` of `q` whose expansion at `q = 0` is `T_n = transverseCoeff n`. -/
noncomputable def noGoA_transverseSlice (q₀ : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (transRat n (2 * n))

/-- The transverse slice does not depend on the choice of the rational functions: for every
family `T n ∈ ℚ(q)` with expansions `T_n`, it is `Σ_n T_n(q₀) uⁿ`. -/
theorem noGoA_transverseSlice_eq (T : ℕ → RatFunc ℚ)
    (hT : ∀ n, ((T n : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) (q₀ : ℂ) :
    (PowerSeries.mk fun n ↦ RatFunc.eval (algebraMap ℚ ℂ) q₀ (T n)) =
      noGoA_transverseSlice q₀ := by
  ext n
  rw [noGoA_transverseSlice, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    eq_transRat_of_coe_eq (le_refl (2 * n)) (hT n)]

/-- For transcendental `q₀` the transverse slice satisfies no algebraic differential equation
over `ℂ(u)` (`equalTransverse_specialization_no_ADE`). -/
theorem noGoA_transverseSlice_not_ADE (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ SatisfiesADE (noGoA_transverseSlice q₀) :=
  equalTransverse_specialization_no_ADE _ (fun n ↦ coe_transRat n (2 * n) (le_refl _)) q₀ hq₀

/-- **Transverse slice, variable `u = tanh² K_⊥`.** For `tanh² K_0 = q₀` transcendental over
`ℚ`, the reduced pressure `F(q₀, u)` is not of Onsager type as a series in `u`. -/
theorem noGoA_transverseSlice_not_onsagerType (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ OnsagerType (noGoA_ofPS (noGoA_transverseSlice q₀)) :=
  noGoA_not_type_of_not_ADE (noGoA_transverseSlice_not_ADE q₀ hq₀)

/-- **Transverse slice, variable `s = tanh K_⊥`.** For transcendental `q₀`, the series
`F(q₀, s²)` is not of Onsager type as a series in `s`. -/
theorem noGoA_transverseSlice_not_onsagerType_sq (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS (noGoA_transverseSlice q₀))) :=
  noGoA_not_type_sq_of_not_ADE (noGoA_transverseSlice_not_ADE q₀ hq₀)

/-- **Transverse slice of the full pressure.** For transcendental `q₀` and all constants
`c, μ ∈ ℂ`, the series `c + μ ln(1 - s²) + F(q₀, s²)` is not of Onsager type in `s = tanh K_⊥`.
The pressure of the model with `K_1 = K_2 = K_⊥` at the frozen value `tanh² K_0 = q₀` is the
case `c = ln 2 - ½ ln(1 - q₀)`, `μ = -1`. -/
theorem noGoA_transverseSlice_pressure_not_onsagerType (q₀ : ℂ) (hq₀ : Transcendental ℚ q₀)
    (c μ : ℂ) :
    ¬ OnsagerType (MvPowerSeries.C c +
      μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
      onsager_sq (noGoA_ofPS (noGoA_transverseSlice q₀))) :=
  noGoA_not_type_sq_log
    (fun hD ↦ noGoA_transverseSlice_not_ADE q₀ hq₀ (onsager_ade_satisfiesADE_of_isDFinite hD))
    c μ

/-- **An explicit coupling.** At the longitudinal coupling `K_0 = 1/10` (so that
`q₀ = tanh²(1/10)`, a transcendental number below `1/100`), the reduced pressure as a series in
`u = tanh² K_⊥`, the same series in `s = tanh K_⊥`, and the pressure
`ln 2 - ½ ln(1 - q₀) - ln(1 - s²) + F(q₀, s²)` are not of Onsager type. -/
theorem noGoA_transverseSlice_tanh_not_onsagerType :
    ¬ OnsagerType (noGoA_ofPS (noGoA_transverseSlice ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ))) ∧
      ¬ OnsagerType
        (onsager_sq (noGoA_ofPS (noGoA_transverseSlice ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ)))) ∧
      ¬ OnsagerType (MvPowerSeries.C
          ((Real.log 2 - 1 / 2 * Real.log (1 - Real.tanh (1 / 10) ^ 2) : ℝ) : ℂ) +
        (-1 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        onsager_sq (noGoA_ofPS (noGoA_transverseSlice ((Real.tanh (1 / 10) ^ 2 : ℝ) : ℂ)))) :=
  ⟨noGoA_transverseSlice_not_onsagerType _ combH_tanh_sq_transcendental,
    noGoA_transverseSlice_not_onsagerType_sq _ combH_tanh_sq_transcendental,
    noGoA_transverseSlice_pressure_not_onsagerType _ combH_tanh_sq_transcendental _ _⟩

/-! ## Low temperature: the longitudinal coupling frozen -/

/-- **Low-temperature slice, variable `u = e^{-4K_⊥}`.** For `e^{-4K_x} = Q₀` transcendental
over `ℚ`, the reduced low-temperature pressure `f(Q₀, u) = Σ_m a_m(Q₀) uᵐ` is not of Onsager
type as a series in `u`. -/
theorem noGoA_lowTSlice_not_onsagerType (Q₀ : ℂ) (hQ₀ : Transcendental ℚ Q₀) :
    ¬ OnsagerType (noGoA_ofPS (lowTC_slice Q₀)) :=
  noGoA_not_type_of_not_ADE (lowTC_slice_not_ADE Q₀ hQ₀)

/-- **Low-temperature slice, variable `v = e^{-2K_⊥}`.** For transcendental `Q₀`, the series
`f(Q₀, v²)` is not of Onsager type as a series in `v`. -/
theorem noGoA_lowTSlice_not_onsagerType_sq (Q₀ : ℂ) (hQ₀ : Transcendental ℚ Q₀) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS (lowTC_slice Q₀))) :=
  noGoA_not_type_sq_of_not_ADE (lowTC_slice_not_ADE Q₀ hQ₀)

/-- **Low-temperature slice of the partition function.** For transcendental `Q₀`, the slice of
the normalised partition function per site `exp f` at `e^{-4K_x} = Q₀` is not of Onsager type,
in `u = e^{-4K_⊥}` or in `v = e^{-2K_⊥}`. -/
theorem noGoA_lowTPartitionSlice_not_onsagerType (Q₀ : ℂ) (hQ₀ : Transcendental ℚ Q₀) :
    ¬ OnsagerType (noGoA_ofPS (lowTC_evalSlice lowTC_partition Q₀)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (lowTC_evalSlice lowTC_partition Q₀))) :=
  ⟨noGoA_not_type_of_not_ADE (lowTC_partitionSlice_not_ADE Q₀ hQ₀),
    noGoA_not_type_sq_of_not_ADE (lowTC_partitionSlice_not_ADE Q₀ hQ₀)⟩

/-- **Bridge to the analytic pressure.** For `|Q₀|, |u| < e^{-24}` the slice series sums to the
analytic reduced low-temperature pressure: `F(Q₀, u) = Σ_m [uᵐ] (lowTC_slice Q₀) uᵐ`, where the
coefficients of `noGoA_ofPS (lowTC_slice Q₀)` are those of `lowTC_slice Q₀`
(`noGoA_coeff_ofPS`). -/
theorem noGoA_lowTSlice_hasSum (Q₀ u : ℂ) (hQ : ‖Q₀‖ < lowTA_rho) (hu : ‖u‖ < lowTA_rho) :
    HasSum (fun m : ℕ ↦
      MvPowerSeries.coeff (Finsupp.single 0 m) (noGoA_ofPS (lowTC_slice Q₀)) * u ^ m)
      (lowTA_F (Q₀, u)) := by
  simp only [noGoA_coeff_ofPS]
  exact lowTX_hasSum_slice Q₀ u hQ hu

/-! ## The field frozen -/

/-- **Field slice, dimension three, variable `w = e^{-4K}`.** For a field value `e^{-2h} = μ₀`
transcendental over `ℚ`, the reduced pressure `f(μ₀, w)` of the isotropic model on `ℤ³` is not
of Onsager type as a series in `w`. -/
theorem noGoA_isoFldSlice_not_onsagerType (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ OnsagerType (noGoA_ofPS (isoFld_slice μ₀)) :=
  noGoA_not_type_of_not_ADE (isoFld_slice_not_ADE μ₀ hμ)

/-- **Field slice, dimension three, variable `v = e^{-2K}`.** For transcendental `μ₀`, the
series `f(μ₀, v²)` is not of Onsager type as a series in `v`. -/
theorem noGoA_isoFldSlice_not_onsagerType_sq (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ OnsagerType (onsager_sq (noGoA_ofPS (isoFld_slice μ₀))) :=
  noGoA_not_type_sq_of_not_ADE (isoFld_slice_not_ADE μ₀ hμ)

/-- **Field slice, dimension two.** For a field value `e^{-2h} = μ₀` transcendental over `ℚ`,
the reduced pressure of the square-lattice model is not of Onsager type as a series in
`w = e^{-4K}`, nor as a series in `v = e^{-2K}`. (At `μ₀ = 1` it has Onsager's closed form.) -/
theorem noGoA_planeFldSlice_not_onsagerType (μ₀ : ℂ) (hμ : Transcendental ℚ μ₀) :
    ¬ OnsagerType (noGoA_ofPS (planeFld_slice μ₀)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (planeFld_slice μ₀))) :=
  ⟨noGoA_not_type_of_not_ADE (planeFld_slice_not_ADE μ₀ hμ),
    noGoA_not_type_sq_of_not_ADE (planeFld_slice_not_ADE μ₀ hμ)⟩

/-! ## Summary -/

/-- **Slices at transcendental parameter values.** For every `x ∈ ℂ` transcendental over `ℚ`,
none of the following one-variable series is of Onsager type: the high-temperature transverse
slice at `tanh² K_0 = x` (in `tanh² K_⊥`, in `tanh K_⊥`, and with any elementary part
`c + μ ln(1 - s²)`), the low-temperature slice at `e^{-4K_x} = x` (in `e^{-4K_⊥}` and in
`e^{-2K_⊥}`), and the slice of the model in a field at `e^{-2h} = x` (in `e^{-4K}` and in
`e^{-2K}`). -/
theorem noGoA_slices (x : ℂ) (hx : Transcendental ℚ x) :
    ¬ OnsagerType (noGoA_ofPS (noGoA_transverseSlice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (noGoA_transverseSlice x))) ∧
      (∀ c μ : ℂ, ¬ OnsagerType (MvPowerSeries.C c +
        μ • (PowerSeries.log ℂ).subst (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        onsager_sq (noGoA_ofPS (noGoA_transverseSlice x)))) ∧
      ¬ OnsagerType (noGoA_ofPS (lowTC_slice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (lowTC_slice x))) ∧
      ¬ OnsagerType (noGoA_ofPS (isoFld_slice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (isoFld_slice x))) :=
  ⟨noGoA_transverseSlice_not_onsagerType x hx, noGoA_transverseSlice_not_onsagerType_sq x hx,
    noGoA_transverseSlice_pressure_not_onsagerType x hx,
    noGoA_lowTSlice_not_onsagerType x hx, noGoA_lowTSlice_not_onsagerType_sq x hx,
    noGoA_isoFldSlice_not_onsagerType x hx, noGoA_isoFldSlice_not_onsagerType_sq x hx⟩

end Ising3D
