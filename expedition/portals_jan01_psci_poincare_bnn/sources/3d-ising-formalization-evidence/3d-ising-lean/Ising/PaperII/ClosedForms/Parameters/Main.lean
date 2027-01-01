import Ising.PaperII.ClosedForms.Parameters.Isotropic
import Ising.PaperII.ClosedForms.Parameters.Slices
import Ising.PaperII.ClosedForms.Parameters.Families
import Ising.PaperII.ClosedForms.Parameters.Order

/-!
# The no-go theorem for closed forms of Onsager type: table of cases (stage A)

`noGoA_families` collects every exclusion of closed forms of Onsager type (`OnsagerType`,
`OnsagerDefs.lean`) proved in the library for the nearest-neighbour Ising model on `ℤ³` (and,
for comparison, on `ℤ²`), together with the reduction of the one case that stays open. The
model has the couplings `K_0, K_1, K_2` and the field `h`. A case is described by what is done
with each parameter, by the observable, and by the point of expansion:

* `free`: the parameter is a variable of the series;
* `= K_d`: the parameter is tied to (identified with) another one;
* `frozen tr.`: the parameter is a constant at which the expansion variable is transcendental
  over `ℚ`; `frozen alg.`: a constant at which it is algebraic.

## I. Low temperature or high field, dimension three

Expansion at `μ = q_0 = q_1 = q_2 = 0`, where `μ = e^{-2h}` and `q_d = e^{-4K_d}`. The reduced
pressure is the formal limit of `L^{-3} log Ξ_L`; the partition function per site is its
exponential.

```
no.  K_0          K_1     K_2     h            observable                      status
L1   free         free    free    free         reduced pressure                excluded
L2   free         free    = K_1   free         reduced pressure                excluded
L3   free         = K_0   free    free         reduced pressure                excluded
L4   free         free    = K_0   free         reduced pressure                excluded
L5   free         = K_0   = K_0   free         reduced pressure                excluded
L6   free         = K_0   = K_0   free         magnetisation, susceptibility   excluded
L7   free         = K_0   = K_0   frozen tr.   reduced pressure                excluded
L8   free         = K_0   = K_0   frozen alg.  any                             not covered
L9   free         free    = K_1   zero         reduced pressure                excluded
L10  free         free    = K_1   zero         partition function per site     excluded
L11  frozen tr.   free    = K_1   zero         reduced pressure, partition f.  excluded
L12  frozen alg.  free    = K_1   zero         any                             not covered
L13  free         = K_0   = K_0   zero         any                             OPEN
```

Statements. L1: `genFld_not_onsagerType`. L2 to L4: `noGoA_genFld_tied`,
`noGoA_genFld_twoCouplings_not_onsagerType`. L5: `isoFld_not_onsagerType`, and
`isoFld_not_onsagerType_sqrt` in `(e^{-h}, e^{-2K})`. L6: `isoFld_observables_not_onsagerType`.
L7: `noGoA_isoFldSlice_not_onsagerType`, `noGoA_isoFldSlice_not_onsagerType_sq`. L9:
`lowT_not_onsagerType`, `lowT_not_onsagerType_sqrt`. L10: `noGoA_lowTPartition_not_onsagerType`.
L11: `noGoA_lowTSlice_not_onsagerType`, `noGoA_lowTSlice_not_onsagerType_sq`,
`noGoA_lowTPartitionSlice_not_onsagerType`. The zero-field value `μ₀ = 1` of L8 is the
isotropic low-temperature line L13.

## II. High temperature, zero field, dimension three

Expansion at `K = 0` in the variables `t_d = tanh K_d`. The pressure is
`ψ = ln 2 - ½ Σ_d ln(1 - t_d²) + f(t_0², t_1², t_2²)`, the reduced pressure is `f`, the bulk
unit is `e^f` and the partition function per site is `e^ψ`.

```
no.  K_0          K_1          K_2          observable                         status
H1   free         free         free         pressure, formal series            excluded
H2   free         free         free         pressure, function near K = 0      excluded
H3   free         free         = K_1        pressure                           excluded
H4   free         = K_0        free         pressure                           excluded
H5   free         free         = K_0        pressure                           excluded
H6   free         free         t_2 = c t_1  pressure, c² rational positive     excluded
H7   free         free         t_2 = c t_1  pressure, other c                  not covered
H8   free         free         = K_1        bulk unit, partition function      excluded
H9   free         t_1 = c t_0  t_2 = c t_0  pressure, c transcendental         excluded
H10  free         t_1 = c t_0  t_2 = c t_0  pressure, c algebraic, c² ≠ 1      not covered
H11  frozen tr.   free         = K_1        reduced pressure, pressure         excluded
H12  frozen alg.  free         = K_1        any                                not covered
H13  free         = K_0        = K_0        partition function, bulk unit      excluded
H14  free         = K_0        = K_0        pressure                           OPEN
```

Statements. H1: `isingPressure_not_onsagerType`. H2: `isingPressure_no_onsager_integral` (the
formula assumed for `|K_d| < ε`), `isingPressure_no_onsager_integral_ferro` (assumed for
`0 < K_d < ε` only). H3: `isingPressure_not_onsagerType_plane`. H4, H5:
`noGoA_pressure_planes_not_onsagerType` (from the symmetry `noGoA_rename_pressureSeries`). H6:
`noGoA_pressure_ratioPlane_not_onsagerType`, `noGoA_pressure_ratPlane_not_onsagerType`. H8:
`noGoA_anisoBulkUnit_not_onsagerType`, `noGoA_anisoPartition_not_onsagerType`. H9:
`isingPressure_not_onsagerType_ray`. H11: `noGoA_transverseSlice_not_onsagerType` (in
`tanh² K_⊥`), `noGoA_transverseSlice_not_onsagerType_sq` (in `tanh K_⊥`),
`noGoA_transverseSlice_pressure_not_onsagerType` (with the elementary part), and
`noGoA_transverseSlice_tanh_not_onsagerType` (the explicit coupling `K_0 = 1/10`). H13:
`noGoA_iso_observables` (`e^ψ`, `e^{p(z²)}` and `e^{p}`). H14: `noGoA_isoPressure_type_iff`,
`noGoA_iso_open_case`, `ising3D_iso_onsager_consequences`, and the order lower bound
`noGoA_iso_order_bound`, `noGoA_iso_onsager_order` (`NoGoAOrder.lean`).

The rows marked "not covered" cannot be excluded as a whole: H7 with `c = 0` and H12 with
`K_0 = 0` are the square-lattice model at zero field, which has Onsager's closed form, and
H10 with `c = 0` is the one-dimensional chain.

## III. Dimension two (square lattice), low temperature or high field, for comparison

```
no.  K      h            observable         status
P1   free   free         reduced pressure   excluded
P2   free   frozen tr.   reduced pressure   excluded
P3   free   zero         pressure           Onsager's closed form
```

Statements. P1: `planeFld_not_onsagerType`, `planeFld_not_onsagerType_sqrt`. P2:
`noGoA_planeFldSlice_not_onsagerType`. P3 is Onsager's theorem; it is not formalised here.

## The open case

Every excluded case has two independent variables, or one variable and a transcendental
constant, or is an exponential on the isotropic line. The isotropic zero-field pressure in its
single coupling (H14) is none of these. By the generic criterion of stage A1
(`noGoA_isDFinite_of_type`: in one variable, Onsager type implies D-finite) a closed form of
Onsager type for it would make the series `p` D-finite, with rational exponents at the critical
point and an algebraic critical point if the high-temperature branch is singular there.
Whether `p` is D-finite is an open problem; a proof that it is not would close H14 through
`noGoA_iso_open_case`. What is proved about H14 without hypothesis is a lower bound for the
order: `z, F, F', F''` are algebraically independent (`artIndep_main`), so neither `ψ(z)` nor
`F(z) = p(z²)` nor `p(t)` satisfies a linear differential equation of order at most two with
polynomial coefficients, homogeneous or inhomogeneous (`noGoA_iso_order_bound`); an
Onsager-type formula for `ψ` would therefore have minimal annihilating order at least `3`
(`noGoA_iso_onsager_order`). Nothing more is claimed here about H14, and nothing about L13 or
about the rows marked "not covered".
-/

set_option autoImplicit false

open scoped PowerSeries
open Filter Topology

namespace Ising3D

open MvPowerSeries

/-- **The no-go theorem for closed forms of Onsager type, table of cases.** For the
nearest-neighbour Ising model on `ℤ³`:

I. at low temperature or high field, the reduced pressure is not of Onsager type with three
couplings and a field, with two couplings and a field (any pair of couplings tied), with one
coupling and a field (also in the square-root variables; nor are the magnetisation and the
susceptibility), nor with two couplings at zero field (also in the square-root variables; nor
is the partition function per site);

II. at high temperature and zero field, the pressure series is not of Onsager type with three
couplings, on each of the three planes of two equal couplings, on every plane
`tanh K_2 = c tanh K_1` with `c²` a positive rational, and on every ray
`tanh K_1 = tanh K_2 = c tanh K_0` with `c` transcendental; the bulk unit and the partition
function per site of the family `K_1 = K_2` are not of Onsager type; and no integral formula
of Onsager type holds for the pressure as a function of the couplings near infinite
temperature, even if it is assumed for ferromagnetic couplings only;

III. with one parameter frozen at a value `x` transcendental over `ℚ`, the remaining
one-variable series is not of Onsager type: the high-temperature transverse slice (in
`tanh² K_⊥`, in `tanh K_⊥`, and with any elementary part `c + μ ln(1 - s²)`, which includes the
pressure), the low-temperature slice of the reduced pressure and of the partition function, and
the slice of the model in a field;

IV. on the isotropic zero-field line, the partition function per site `2 exp(ψ - ln 2)`, the
bulk unit `exp(p(z²))` and `exp(p)` are not of Onsager type; none of `ψ(z)`, `F(z) = p(z²)` and
`p(t)` satisfies a linear differential equation of order at most two with polynomial
coefficients, homogeneous or inhomogeneous; the pressure `ψ` is of Onsager type if and only if
`p(z²)` is, and in that case `ψ` is D-finite with minimal annihilating order at least `3`; in
that case, or if `p(t)` is of Onsager type, the series `p` is D-finite with minimal annihilating
order at least `3`, the reduced pressure has a rational local expansion at the critical point,
every exponent of a power-law singular part there is rational, and the critical point is
algebraic if the high-temperature branch is singular there;

V. for the square lattice in a field, the reduced pressure is not of Onsager type, nor is its
slice at a transcendental field value.

The isotropic zero-field pressure (item IV), the slices, rays and planes at algebraic values of
the frozen or tying constant not listed above, and the isotropic low-temperature line are not
excluded. -/
theorem noGoA_families :
    (¬ OnsagerType (map (algebraMap ℚ ℂ) genFld_freeEnergy) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 2, 2] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 1, 2] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 2, 1] j) : MvPowerSeries (Fin 3) ℂ))
        (map (algebraMap ℚ ℂ) genFld_freeEnergy)) ∧
      ¬ OnsagerType (map (algebraMap ℚ ℂ) isoFld_freeEnergy) ∧
      ¬ OnsagerType (onsager_sq (map (algebraMap ℚ ℂ) isoFld_freeEnergy)) ∧
      ¬ OnsagerType (map (algebraMap ℚ ℂ) isoFld_magnetization) ∧
      ¬ OnsagerType (map (algebraMap ℚ ℂ) isoFld_susceptibility) ∧
      ¬ OnsagerType (map (algebraMap ℚ ℂ) lowT_freeEnergy) ∧
      ¬ OnsagerType (onsager_sq (map (algebraMap ℚ ℂ) lowT_freeEnergy)) ∧
      ¬ OnsagerType (map (algebraMap ℚ ℂ) lowTC_partition) ∧
      ¬ OnsagerType (onsager_sq (map (algebraMap ℚ ℂ) lowTC_partition))) ∧
    (¬ OnsagerType onsager_pressureSeries ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 0, 1] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      ¬ OnsagerType (subst (fun j ↦ (X (![0, 1, 0] j) : MvPowerSeries (Fin 2) ℂ))
        onsager_pressureSeries) ∧
      (∀ (c : ℂ) (ρ : ℚ), 0 < ρ → c ^ 2 = (ρ : ℂ) →
        ¬ OnsagerType (subst (![X 0, X 1, c • X 1] : Fin 3 → MvPowerSeries (Fin 2) ℂ)
          onsager_pressureSeries)) ∧
      (∀ c : ℂ, Transcendental ℚ c →
        ¬ OnsagerType (subst (![X 0, c • X 0, c • X 0] : Fin 3 → MvPowerSeries (Fin 1) ℂ)
          onsager_pressureSeries)) ∧
      ¬ OnsagerType ((PowerSeries.exp ℂ).subst (map (algebraMap ℚ ℂ) equalTransverse)) ∧
      ¬ OnsagerType
        (onsager_sq ((PowerSeries.exp ℂ).subst (map (algebraMap ℚ ℂ) equalTransverse))) ∧
      ¬ OnsagerType comb_anisoPartition ∧
      ¬ OnsagerType (onsager_sq comb_anisoPartition) ∧
      (¬ ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
          (P : Fin k → MvPolynomial (Fin 3) (onsager_Angle m)) (ε : ℝ),
        0 < ε ∧ (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧
          ∀ K : Fin 3 → ℝ, (∀ d, |K d| < ε) →
            ((pressure K 0 : ℝ) : ℂ) = c + ∑ i, lam i * ((2 * Real.pi : ℂ) ^ m)⁻¹ *
              ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
                Complex.log (onsager_eval (P i) (fun d ↦ Real.tanh (K d)) θ)) ∧
      (¬ ∃ (m k : ℕ) (c : ℂ) (lam : Fin k → ℂ)
          (P : Fin k → MvPolynomial (Fin 3) (onsager_Angle m)) (ε : ℝ),
        0 < ε ∧ (∀ i, MvPolynomial.constantCoeff (P i) = 1) ∧
          ∀ K : Fin 3 → ℝ, (∀ d, 0 < K d ∧ K d < ε) →
            ((pressure K 0 : ℝ) : ℂ) = c + ∑ i, lam i * ((2 * Real.pi : ℂ) ^ m)⁻¹ *
              ∫ θ in Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc 0 (2 * Real.pi)),
                Complex.log (onsager_eval (P i) (fun d ↦ Real.tanh (K d)) θ))) ∧
    (∀ x : ℂ, Transcendental ℚ x →
      ¬ OnsagerType (noGoA_ofPS (noGoA_transverseSlice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (noGoA_transverseSlice x))) ∧
      (∀ c μ : ℂ, ¬ OnsagerType (C c +
        μ • (PowerSeries.log ℂ).subst (-(X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        onsager_sq (noGoA_ofPS (noGoA_transverseSlice x)))) ∧
      ¬ OnsagerType (noGoA_ofPS (lowTC_slice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (lowTC_slice x))) ∧
      ¬ OnsagerType (noGoA_ofPS (lowTC_evalSlice lowTC_partition x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (lowTC_evalSlice lowTC_partition x))) ∧
      ¬ OnsagerType (noGoA_ofPS (isoFld_slice x)) ∧
      ¬ OnsagerType (onsager_sq (noGoA_ofPS (isoFld_slice x)))) ∧
    (¬ OnsagerType (C (2 : ℂ) * (PowerSeries.exp ℂ).subst
        (onsager_isoPressureSeries - C (Real.log 2 : ℂ))) ∧
      ¬ OnsagerType ((PowerSeries.exp ℂ).subst (onsager_sq onsager_gl_isoFin)) ∧
      ¬ OnsagerType ((PowerSeries.exp ℂ).subst onsager_gl_isoFin) ∧
      noGoA_NoOrderTwo (rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
      noGoA_NoOrderTwo artIndepF ∧
      noGoA_NoOrderTwo (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
      (OnsagerType onsager_isoPressureSeries ↔ OnsagerType (onsager_sq onsager_gl_isoFin)) ∧
      (OnsagerType onsager_isoPressureSeries →
        IsDFinite (rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
          ∃ m, 3 ≤ m ∧
            combQI_IsMinOrder (rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) m) ∧
      (OnsagerType onsager_isoPressureSeries ∨ OnsagerType onsager_gl_isoFin →
        IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
          (∃ m, 3 ≤ m ∧
            combQI_IsMinOrder (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) m) ∧
          HasRationalLocalExpansion reducedPressure criticalT ∧
          (∀ (g : ℝ → ℝ) (A θ : ℝ), AnalyticAt ℝ g criticalT → A ≠ 0 →
            Tendsto (fun t : ℝ ↦ (reducedPressure t - g t) / (criticalT - t) ^ θ)
              (𝓝[<] criticalT) (𝓝 A) → ∃ r : ℚ, (r : ℝ) = θ) ∧
          (HSingL → IsAlgebraic ℚ criticalT))) ∧
    (¬ OnsagerType (map (algebraMap ℚ ℂ) planeFld_freeEnergy) ∧
      ¬ OnsagerType (onsager_sq (map (algebraMap ℚ ℂ) planeFld_freeEnergy)) ∧
      ∀ x : ℂ, Transcendental ℚ x →
        ¬ OnsagerType (noGoA_ofPS (planeFld_slice x)) ∧
        ¬ OnsagerType (onsager_sq (noGoA_ofPS (planeFld_slice x)))) := by
  refine ⟨⟨genFld_not_onsagerType, noGoA_genFld_twoCouplings_not_onsagerType.1,
      noGoA_genFld_twoCouplings_not_onsagerType.2.1,
      noGoA_genFld_twoCouplings_not_onsagerType.2.2, isoFld_not_onsagerType,
      isoFld_not_onsagerType_sqrt, isoFld_observables_not_onsagerType.1,
      isoFld_observables_not_onsagerType.2, lowT_not_onsagerType, lowT_not_onsagerType_sqrt,
      noGoA_lowTPartition_not_onsagerType.1, noGoA_lowTPartition_not_onsagerType.2⟩,
    ⟨isingPressure_not_onsagerType, isingPressure_not_onsagerType_plane,
      noGoA_pressure_planes_not_onsagerType.1, noGoA_pressure_planes_not_onsagerType.2.1,
      noGoA_pressure_ratioPlane_not_onsagerType, isingPressure_not_onsagerType_ray,
      noGoA_anisoBulkUnit_not_onsagerType.1, noGoA_anisoBulkUnit_not_onsagerType.2,
      noGoA_anisoPartition_not_onsagerType.1, noGoA_anisoPartition_not_onsagerType.2,
      isingPressure_no_onsager_integral, isingPressure_no_onsager_integral_ferro⟩,
    fun x hx ↦ ⟨noGoA_transverseSlice_not_onsagerType x hx,
      noGoA_transverseSlice_not_onsagerType_sq x hx,
      noGoA_transverseSlice_pressure_not_onsagerType x hx,
      noGoA_lowTSlice_not_onsagerType x hx, noGoA_lowTSlice_not_onsagerType_sq x hx,
      (noGoA_lowTPartitionSlice_not_onsagerType x hx).1,
      (noGoA_lowTPartitionSlice_not_onsagerType x hx).2,
      noGoA_isoFldSlice_not_onsagerType x hx, noGoA_isoFldSlice_not_onsagerType_sq x hx⟩,
    ⟨noGoA_iso_observables.1, noGoA_iso_observables.2.1, noGoA_iso_observables.2.2,
      noGoA_isoPressure_noOrderTwo, noGoA_artIndepF_noOrderTwo,
      noGoA_isotropicSeries_noOrderTwo, noGoA_isoPressure_type_iff,
      fun h ↦ ⟨(noGoA_iso_onsager_order h).1, (noGoA_iso_onsager_order h).2.1⟩, fun h ↦ ?_⟩,
    ⟨planeFld_not_onsagerType, planeFld_not_onsagerType_sqrt,
      noGoA_planeFldSlice_not_onsagerType⟩⟩
  have hD : IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) :=
    h.elim noGoA_iso_open_case.1 noGoA_iso_open_case.2.2
  exact ⟨hD, noGoA_minOrder_ge_three noGoA_isotropicSeries_noOrderTwo hD,
    isDFinite_isotropicSeries_consequences hD⟩

end Ising3D
