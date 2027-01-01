import Ising.PaperII.ClosedForms.RealSymbols.Product

/-!
# Stage NoGoG: no formula with real linear symbols and weights of one sign (leaf)

Notation. `p = isotropicSeries` is the high-temperature series of the zero-field pressure of
the nearest-neighbour Ising model on `ℤ³` in the variable `t = tanh² K`, without its elementary
part: the pressure is `ln 2 - (3/2) log(1 - t) + p(t)`. `noGoC_toFin p` is `p` as a complex
series in one coupling and `onsager_sq (noGoC_toFin p)` is `p(z²)`, the same series in the
variable `z = tanh K`. `⟨·⟩` is the torus mean (`onsager_torusMean`), the constant term in the
angles.

The class (`noGoG_PosLinType`, frozen in `NoGoGDefs`): `F = c + s Σ_i w_i ⟨log(1 - t a_i)⟩`
with a complex constant `c`, a real factor `s`, weights `w_i ≥ 0` and Laurent polynomials `a_i`
in any number `m` of angles that are real on the torus (`noGoG_SelfAdjoint`). The class
`noGoG_PosProdType` (`NoGoGProduct`) allows symbols `∏_j (1 - t a_{ij})` that are products of
such factors; it is the same class.

The argument (positivity; `ANCHOR.md` of 3 December 2026, route N1):

1. `[tⁿ] ⟨log(1 - t a)⟩ = -⟨aⁿ⟩ / n` for `n ≥ 1` (`noGoG_coeff_torusMean_log`);
2. for self-adjoint `a` and real `ξ`, `Σ_{i,j} ξ_i ξ_j ⟨a^{i+j+2}⟩ = ⟨b · b⟩ = Σ_β |b_β|² ≥ 0`
   with `b = Σ_i ξ_i a^{i+1}` (`noGoG_coeff_mul_self`, `noGoG_hankel_nonneg`);
3. hence the Hankel form of `ν_k = (k+2) [t^{k+2}] F` is `σ` times a nonnegative real number,
   with one real `σ` for all `K` and `ξ` (`noGoG_criterion`);
4. for `p` the form is `6` at `ξ = (1)` and `-1006776` at `ξ = (2525, -275, 4)`
   (`noGoG_iso_form_pos`, `noGoG_iso_form_neg`), from `p_2, …, p_6` only.

Files of the stage: `NoGoGDefs` (frozen definitions), `NoGoGCoeff` (step 1, the inclusion in
`OnsagerType`), `NoGoGHankel` (step 2), `NoGoGCriterion` (steps 3 and 4), `NoGoGProduct`
(products of linear factors), this file (`noGoG_main`).

## What is NOT covered

The exclusion concerns one subclass of `OnsagerType`. It says nothing about:

* complex symbols, or symbols `1 - t a` with `a` not self-adjoint (not real on the torus);
* weights of both signs (the numbers `s w_i` must all have the sign of `s`), or complex
  multipliers;
* symbols that are not products of real linear factors in `t`, that is polynomials in the
  coupling that have a non-real root for some point of the torus. Onsager's own formula for the
  square lattice is of this kind in the variable `tanh K`: its symbol
  `(1 + z²)² - 2 z (1 - z²)(cos θ₁ + cos θ₂)` has the roots `z = ± i` where
  `cos θ₁ + cos θ₂ = 0`;
* other expansion variables: the class is not invariant under a change of the variable. In
  the variable `κ = 2 sinh 2K / cosh² 2K` Onsager's formula reads
  `ln(2 cosh 2K) + ½ ⟨log(1 - κ (cos θ₁ + cos θ₂)/2)⟩`, with a real linear symbol and a
  positive weight. Only the series in `t = tanh² K` and in `z = tanh K` are treated here;
* the full pressure `-(3/2) log(1 - t) + p` (or `onsager_isoPressureSeries`): with the five
  coefficients of the library the `3 × 3` Hankel form of the full pressure is positive
  definite (leading minors `15/2`, `1080`, `629586`), so the test excludes nothing; the
  exclusion found numerically (`evidence/onsager_2026_12_03/ANCHOR.md`) needs two further
  coefficients, which are not theorems of the library.

Whether the isotropic zero-field pressure series is of Onsager type remains open.
-/

set_option autoImplicit false

namespace Ising3D

/-- **No formula with real linear symbols and weights of one sign.** Summary of stage NoGoG.

1. The class `noGoG_PosLinType` (`F = c + s Σ_i w_i ⟨log(1 - t a_i)⟩`, `s` real, `w_i ≥ 0`,
   `a_i` real on the torus, any number of angles) is contained in `OnsagerType`.
2. The class with symbols `∏_j (1 - t a_{ij})`, `a_{ij}` real on the torus
   (`noGoG_PosProdType`), is the same class.
3. Criterion: for `F` of the class the Hankel form of `ν_k = (k+2) [t^{k+2}] F` is real and
   has one sign: there is a real `σ` such that for all `K` and all real `ξ_0, …, ξ_K` the
   number `Σ_{i,j ≤ K} ξ_i ξ_j (i+j+2) [t^{i+j+2}] F` is `σ r` with a real `r ≥ 0`.
4. The isotropic series `p` of the simple-cubic Ising model is not of the class, neither as a
   series in `t = tanh² K` nor as the series `p(z²)` in `z = tanh K`; the same for the class
   with products.

NOT covered: complex or non-self-adjoint `a_i`; weights of both signs; symbols that are not
products of real linear factors in the coupling (Onsager's square-lattice symbol in the
variable `tanh K` is not such a product); series in other expansion variables (the class
depends on the variable); the full pressure `-(3/2) log(1 - t) + p`, for which the `3 × 3`
form built from the coefficients of the library is positive definite and the exclusion would
need two coefficients that the library does not have. The general question (is the pressure of
Onsager type?) stays open. -/
theorem noGoG_main :
    (∀ F : MvPowerSeries (Fin 1) ℂ, noGoG_PosLinType F → OnsagerType F) ∧
    (∀ F : MvPowerSeries (Fin 1) ℂ, noGoG_PosProdType F ↔ noGoG_PosLinType F) ∧
    (∀ F : MvPowerSeries (Fin 1) ℂ, noGoG_PosLinType F →
      ∃ σ : ℝ, ∀ (K : ℕ) (ξ : ℕ → ℝ), ∃ r : ℝ, 0 ≤ r ∧
        ∑ i ∈ Finset.range (K + 1), ∑ j ∈ Finset.range (K + 1),
          ((ξ i * ξ j : ℝ) : ℂ) * (((i + j + 2 : ℕ) : ℂ) *
            MvPowerSeries.coeff (Finsupp.single 0 (i + j + 2)) F) = ((σ * r : ℝ) : ℂ)) ∧
    ¬ noGoG_PosLinType (noGoC_toFin isotropicSeries) ∧
    ¬ noGoG_PosLinType (onsager_sq (noGoC_toFin isotropicSeries)) ∧
    ¬ noGoG_PosProdType (noGoC_toFin isotropicSeries) ∧
    ¬ noGoG_PosProdType (onsager_sq (noGoC_toFin isotropicSeries)) :=
  ⟨fun _ ↦ noGoG_posLinType_onsagerType, noGoG_posProdType_iff, fun _ ↦ noGoG_criterion,
    noGoG_iso_not_posLinType, noGoG_isoSq_not_posLinType, noGoG_iso_not_posProdType,
    noGoG_isoSq_not_posProdType⟩

end Ising3D
