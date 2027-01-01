import Ising.PaperII.ClosedForms.Decomposition.Stab
import Ising.PaperII.ClosedForms.Decomposition.Isotropic

/-!
# Stage NoGoD: the decomposition `F₃ = ½ TM log det 𝒜 + F_int` (leaf)

The isotropic zero-field series `F₃(z)` of the cubic lattice (`cubAB_F3`, `z = tanh K`) splits
into a Pfaffian part and an interacting part.

* `NoGoDDefs`: the definitions `noGoD_lau`, `noGoD_symPoly`, `noGoD_P`, `noGoD_tau`,
  `noGoD_Fpf`, `noGoD_Fint`, `noGoD_S`;
* `NoGoDJacobi`: `noGoD_jacobi`, `D(det M) = Tr(adj(M) · D M)` for a derivation `D`;
* `NoGoDSymbol`: `noGoD_tau_eq`, `noGoD_tau_even`, `noGoD_P_constantCoeff`, `noGoD_P_intSym`,
  `noGoD_torusMean_log`;
* `NoGoDPeriod`: `noGoD_trace_period`, `noGoD_pf_euler`;
* `NoGoDStab`: `noGoD_S_two`, `noGoD_torus_eq`, `noGoD_log_S`, `noGoD_Fint_two`;
* `NoGoDIso`: `noGoD_toFin_F3`, `noGoD_iso_decomposition`;
* this file: `noGoD_Fpf_onsagerInt` and the summary `noGoD_main`.

In words:

* the symbol `P = det 𝒜(z, X)` of the `18 × 18` matching matrix is a polynomial in the coupling
  with integer Laurent-polynomial coefficients in three angles and `P(0, X) = 1`; the torus
  mean of its logarithm is `2 F_pf`, `F_pf = ∑_{n ≥ 1} τ_{n-1} zⁿ / (2n)` with
  `τ_k = [z^k X^0] Tr(𝒜₁ 𝒢)`;
* on the decorated torus of size `L ≥ 3`, `P_{T_L} = Pf A_L · S_L` with `S_L ∈ 1 + 2 z ℤ⟦z⟧`,
  `[zⁿ] log Pf A_L = L³ [zⁿ] F_pf` for `n < L` and `[zⁿ] log S_L = L³ [zⁿ] F_int` for
  `2n < L`, where `F_int = F₃ - F_pf`;
* hence `F_int ∈ 2 ℤ_(2)⟦z⟧`, and the library's pressure series is
  `ψ = ln 2 - (3/2) log(1 - t²) + ½ TM log det 𝒜 + F_int`.
-/

set_option autoImplicit false

namespace Ising3D

/-- **The Pfaffian part is of Onsager type with an integer symbol**: `F_pf = ½ TM log det 𝒜`
(three angles, one term, multiplier `½`, no constant). -/
theorem noGoD_Fpf_onsagerInt : noGoC_OnsagerInt (noGoC_toFin noGoD_Fpf) := by
  refine ⟨3, 1, 0, fun _ ↦ 1 / 2, fun _ ↦ noGoD_P, fun _ ↦ noGoD_P_constantCoeff,
    fun _ ↦ noGoD_P_intSym, ?_⟩
  rw [map_zero, zero_add, Fin.sum_univ_one, noGoD_torusMean_log, noGoD_half_toFin]

/-- **Stage NoGoD, summary.** The isotropic pressure series is an elementary part, plus `½`
times the torus mean of `log det 𝒜` (an Onsager-type term whose symbol `det 𝒜` has integer
coefficients and constant term `1`, equal to `2 F_pf`), plus the interacting part
`F_int = F₃ - F_pf`; the interacting part lies in `2 ℤ_(2)⟦z⟧`, and on every torus of size
`L ≥ 3` its coefficients of degree `n < L / 2` are those of `L⁻³ log S_L`. -/
theorem noGoD_main :
    (onsager_isoPressureSeries =
      MvPowerSeries.C (Real.log 2 : ℂ) -
        (3 / 2 : ℂ) • (PowerSeries.log ℂ).subst
          (-(MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℂ) ^ 2) +
        (1 / 2 : ℂ) • onsager_torusMean (onsager_log noGoD_P) + noGoC_toFin noGoD_Fint) ∧
    MvPolynomial.constantCoeff noGoD_P = 1 ∧ noGoC_IntSym noGoD_P ∧
    onsager_torusMean (onsager_log noGoD_P) = noGoC_toFin (2 • noGoD_Fpf) ∧
    cubAB_F3 = noGoD_Fpf + noGoD_Fint ∧
    (∀ n, noGoC_TwoDvd (PowerSeries.coeff n noGoD_Fint)) ∧
    ∀ (L : ℕ) [NeZero L], 3 ≤ L → ∀ n, 2 * n < L →
      PowerSeries.coeff n ((PowerSeries.log ℚ).subst
        (PowerSeries.map (Int.castRingHom ℚ) (noGoD_S L) - 1)) =
      (L : ℚ) ^ 3 * PowerSeries.coeff n noGoD_Fint :=
  ⟨noGoD_iso_decomposition, noGoD_P_constantCoeff, noGoD_P_intSym, noGoD_torusMean_log,
    noGoD_F3_eq, noGoD_Fint_two, fun L _ hL n hn ↦ noGoD_log_S L hL n hn⟩

end Ising3D
