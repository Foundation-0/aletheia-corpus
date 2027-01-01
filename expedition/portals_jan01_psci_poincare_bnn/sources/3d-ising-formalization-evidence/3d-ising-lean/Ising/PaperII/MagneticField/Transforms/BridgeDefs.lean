import Ising.PaperII.MagneticField.Transforms.PhiDefs
import Ising.PaperII.Moments.Tori.Definitions
import Ising.PaperII.Moments.Transforms.Catalan

/-!
# Stage ExAI (second part): the finite bridge, the transformed density, the finite unit
# (definitions)

`cubic_ising_onsager.tex`, subsection "The finite-volume identity" (tex l.807-827) and appendix
"Integer product factors and convergence" (tex l.3948-3953).

Variables. The low-temperature variables are `y = e^{-4K}` (inner polynomial variable) and
`ζ = e^{-2h}` (outer variable); the folded field variable is `ξ = ζ/(1 + ζ)²`, whose formal
inverse `ζ(ξ) = ξ (1 + ζ)²` is the Catalan series `exAA_catR` of stage ExAA. A series in `ξ`
with polynomial coefficients in `y` is an element of `(ℤ[X])⟦X⟧` or `(ℚ[X])⟦X⟧`. The
high-temperature variables are `v = tanh K` and `q = tanh² h = 1 - 4ξ`, and
`y = ((1 - v)/(1 + v))²`.

* `exAI_yser R`: the power series `y(v) = ((1 - v)/(1 + v))² ∈ R⟦v⟧`;
* `exAI_yv R : ℤ[X] →+* R⟦X⟧`: the substitution `y ↦ y(v)` on integer polynomials in `y`;
  `exAI_yvQ : ℚ[X] →+* ℚ⟦X⟧`, the same on rational polynomials;
* `exAI_G L`: `G_L(y, ξ) = Q_L^mag(y, ζ)/(1 + ζ)^N`, `ζ = ζ(ξ)`, `N = L³` (the left side of
  `field:finite-bridge`), a series in `ξ` over `ℤ[y]`; it is a polynomial in `ξ` of degree at
  most `N/2` (`exAI_G_eq_W`); `exAI_Gser L`, the same series over `ℚ[y]`;
* `exAI_Pxi L`: the polynomial `P_L(v, 1 - 4ξ)` in the variables `v` (variable `0`) and `ξ`
  (variable `1`), the numerator of the right side of `field:finite-bridge`;
* `exAI_DL L`: the transformed density `D_L(y, ξ) = -(ξ/N) ∂_ξ log G_L` (`field:D-transform`),
  a series in `ξ` over `ℚ[y]`;
* `exAI_D n`: the stable coefficient `D_n(y) = [ξ^n] D(y, ξ) ∈ ℤ[y]` (tex l.818), the integer
  polynomial whose image in `ℚ[y]` is `[ξ^n] D_L` on the torus of side `L = 2n + 3`; by
  `exAI_D_spec` it is the image of `[ξ^n] D_L` for every `L ≥ 2n`;
* `exAI_Ghat L`: the unit `Ĝ_L(y, s) = G_L(y, s/(1 - y))` of tex l.3950, with coefficients
  `[s^n] Ĝ_L = [ξ^n] G_L / (1 - y)^n` (the division is exact: `exAI_Ghat_spec`).
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- The power series `y(v) = ((1 - v)/(1 + v))² = (1 - v)² · ((1 + v)²)⁻¹` in `R⟦v⟧`: the
low-temperature variable `y = e^{-4K}` as a series in the high-temperature activity
`v = tanh K` (`field:finite-bridge`). -/
def exAI_yser (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 - PowerSeries.X) ^ 2 * PowerSeries.invOfUnit ((1 + PowerSeries.X) ^ 2) 1

/-- The substitution `y ↦ y(v) = ((1 - v)/(1 + v))²` of `field:finite-bridge` on integer
polynomials in `y`, with values in the power series in `v` over `R`. -/
def exAI_yv (R : Type*) [CommRing R] : ℤ[X] →+* R⟦X⟧ :=
  eval₂RingHom (Int.castRingHom R⟦X⟧) (exAI_yser R)

/-- The substitution `y ↦ y(v) = ((1 - v)/(1 + v))²` on rational polynomials in `y`. -/
def exAI_yvQ : ℚ[X] →+* ℚ⟦X⟧ :=
  eval₂RingHom (PowerSeries.C : ℚ →+* ℚ⟦X⟧) (exAI_yser ℚ)

/-- The left side `G_L(y, ξ) = Q_L^mag(y, ζ)/(1 + ζ)^N` of `field:finite-bridge` (tex l.809-812),
`N = L³`: a power series in `ξ` with coefficients in `ℤ[y]`, where `ζ = ζ(ξ)` is the Catalan
inverse of `ξ = ζ/(1 + ζ)²`. -/
def exAI_G (L : ℕ) [NeZero L] : (ℤ[X])⟦X⟧ :=
  ((exAH_Q L : (ℤ[X])[X]) : (ℤ[X])⟦X⟧).subst (exAA_catR ℤ[X]) *
    PowerSeries.invOfUnit ((1 + exAA_catR ℤ[X]) ^ (L ^ 3)) 1

/-- `G_L(y, ξ)` as a power series in `ξ` with coefficients in `ℚ[y]`. -/
def exAI_Gser (L : ℕ) [NeZero L] : (ℚ[X])⟦X⟧ :=
  PowerSeries.map (mapRingHom (Int.castRingHom ℚ)) (exAI_G L)

/-- The polynomial `P_L(v, 1 - 4ξ)` in the two variables `v` (variable `0`) and `ξ`
(variable `1`): the torus polynomial `exAI_P L` at `q = 1 - 4ξ` (`field:finite-bridge`). -/
def exAI_Pxi (L : ℕ) [NeZero L] : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, 1 - 4 * MvPolynomial.X 1] (exAI_P L)

/-- The transformed density `D_L(y, ξ) = -(ξ/N) ∂_ξ log G_L(y, ξ)` of `field:D-transform`
(tex l.814-817), `N = L³`: a power series in `ξ` with coefficients in `ℚ[y]`; `log` is the
formal logarithm. -/
def exAI_DL (L : ℕ) [NeZero L] : (ℚ[X])⟦X⟧ :=
  -(((L : ℚ) ^ 3)⁻¹ • (PowerSeries.X *
    d⁄dX ((PowerSeries.log ℚ[X]).subst (exAI_Gser L - 1) : (ℚ[X])⟦X⟧)))

open Classical in
/-- The stable coefficient `D_n(y) = [ξ^n] D(y, ξ) ∈ ℤ[y]` of the transformed density
(tex l.818): the integer polynomial whose image in `ℚ[y]` is the coefficient of `ξ^n` of `D_L`
on the torus of side `L = 2n + 3` (the value `0` is used if there were none). By `exAI_D_spec`
such a polynomial exists and its image is `[ξ^n] D_L` for every torus of side `L ≥ 2n`. -/
def exAI_D (n : ℕ) : ℤ[X] :=
  if h : ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = PowerSeries.coeff n (exAI_DL (2 * n + 3))
  then Classical.choose h else 0

/-- The unit `Ĝ_L(y, s) = G_L(y, s/(1 - y))` of tex l.3950 (`s = (1 - y) ξ`): the power series
in `s` over `ℤ[y]` with coefficients `[s^n] Ĝ_L = [ξ^n] G_L / (1 - y)^n`, written as `(-1)^n`
times the quotient of the division by the monic polynomial `(X - 1)^n`. The division is exact
for `L ≥ 3` (`exAI_Ghat_spec`). -/
def exAI_Ghat (L : ℕ) [NeZero L] : (ℤ[X])⟦X⟧ :=
  PowerSeries.mk fun n ↦ (-1) ^ n * (PowerSeries.coeff n (exAI_G L) /ₘ (X - 1) ^ n)

end

end Ising3D
