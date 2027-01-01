import Ising.Shared.Anisotropic.Reduction.Reduce
import Ising.PaperII.Moments.Heights.Height
import Ising.PaperII.Moments.Transforms.Main

set_option autoImplicit false

/-!
# Paper II, Appendix I: definitions for the differential-transcendence chain (stage P2Q)

Source: `appendices/I-differential-transcendence.tex` of "Differential Galois theory and the
exact free energy of the three-dimensional Ising model" (lines 71-331, 513-529, 561-571).

**Differential algebraicity.** The paper (l.73-76) calls a formal series differentially
algebraic over a differential field if it satisfies a nonzero polynomial relation over that
field involving the series and finitely many of its derivatives. Two forms are defined here
for a power series `G ∈ E⟦X⟧` and the derivation `d/dX`, whose constants contain `E`:

* `p2Q_DAlg G` (cleared denominators): a nonzero polynomial in `Y_0, Y_1, …` with
  coefficients in `E[X]` vanishes on the jet `(G, G', G'', …)`. Here `E` is any commutative
  ring, so that coefficient rings such as `ℂ⟦y⟧[t]` are covered (`E = ℂ⟦y⟧`).
* `p2Q_DAlgField G` (the paper's sentence, `E` a field): a nonzero polynomial with
  coefficients in the field `E(X)` vanishes on the jet, inside the field `E((X))` of formal
  Laurent series, which contains both `E(X)` and `E⟦X⟧`.

`P2QField.lean` proves that the two forms agree over a field and that the first form over a
domain is the second over its fraction field.

**The series of Appendix I**, each at a point `y₀` of a commutative `ℚ`-algebra `E` (the
variable `y` of the paper is the case `E = ℂ⟦y⟧`, `ℂ((y))`, `ℚ(y)`, … with `y₀ = y`; a
complex number `y₀` is the case `E = ℂ`):

* `p2Q_fser E y₀ = Σ_m B̃_m(y₀) t^m`, the series `f(t, y)` of (eq:layers), (eq:newton); `B̃_m`
  is `isoFld_fieldCoeff m`, the coefficient of `t^m` of `isoFld_freeEnergy`, a polynomial in
  `y` (the paper's `-G_m(y)/m`);
* `p2Q_calB E y₀ = Σ_n B_n(y₀) ξ^n` and `p2Q_calF E y₀ = Σ_n B_n(y₀) ξ^n / n`, the generating
  functions `𝓑`, `𝓕` of (eq:Bndef), with `B_n = exAE_B n ∈ ℤ[y]`;
* `p2Q_xi E c = c t/(1+t)²`, the substitution of (eq:ftransform) for `c = 1 - y`;
* `p2Q_mom E y₀ n = 2 ξ₀^n B_n(y₀)`, `ξ₀ = (1 - y₀)/4`, the moments `m_n(y)`;
* `p2Q_calK E y₀ = (1 + v) Σ_{n ≥ 1} m_n (-v(2+v))^{n-1}`, the formal germ at `u = 1`
  (`u = 1 + v`, `1 - u² = -v(2+v)`) of the kernel `𝒦(y, u) = u Σ_{n ≥ 1} m_n(y)(1-u²)^{n-1}`
  of (eq:regularized-kernel).

**Layers.** For the degree-growth lemma `lem:degreegap` a series `g = Σ_s C_s(t) y^s` with
polynomial coefficients is stored by its coefficient array in `k⟦y⟧⟦t⟧` (outer variable `t`,
the variable of differentiation; inner variable `y`): `p2Q_ofLayers C`. `p2Q_layer s G` is
the coefficient of `y^s` of `G ∈ k⟦y⟧⟦t⟧`, a power series in `t`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-! ## Differential algebraicity -/

/-- `G ∈ E⟦X⟧` is differentially algebraic over `E[X]` (cleared-denominator form of
App. I l.73-76): a nonzero polynomial `P ∈ E[X][Y_0, Y_1, …]` vanishes on the jet
`(G, G', G'', …)`. Over `E = ℂ` this is the library's `SatisfiesADE`. -/
def p2Q_DAlg {E : Type*} [CommRing E] (G : E⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ E[X], P ≠ 0 ∧
    MvPolynomial.aeval (fun k ↦ spread_iterDeriv k G) P = 0

/-- The canonical embedding `E(X) → E((X))` of the rational functions into the formal Laurent
series (the ring homomorphism of Mathlib's scoped instance `RatFunc.liftAlgebra`). -/
def p2Q_toLaurent (E : Type*) [Field E] : RatFunc E →+* LaurentSeries E :=
  @algebraMap (RatFunc E) (LaurentSeries E) _ _ (RatFunc.liftAlgebra E (LaurentSeries E))

/-- On polynomials the embedding `E(X) → E((X))` is the coercion `E[X] → E⟦X⟧ → E((X))`. -/
theorem p2Q_toLaurent_algebraMap (E : Type*) [Field E] (p : E[X]) :
    p2Q_toLaurent E (algebraMap E[X] (RatFunc E) p) =
      HahnSeries.ofPowerSeries ℤ E (p : E⟦X⟧) := by
  have h : p2Q_toLaurent E (algebraMap E[X] (RatFunc E) p) =
      algebraMap E[X] (LaurentSeries E) p :=
    IsFractionRing.lift_algebraMap
      (FaithfulSMul.algebraMap_injective E[X] (LaurentSeries E)) p
  rw [h]
  rfl

/-- `G ∈ E⟦X⟧` is differentially algebraic over the field `E(X)` (App. I l.73-76, the paper's
wording): a nonzero polynomial with coefficients in `E(X)` vanishes on the jet of `G`, the
jet being read in the Laurent series field `E((X)) ⊇ E(X)`. -/
def p2Q_DAlgField {E : Type*} [Field E] (G : E⟦X⟧) : Prop :=
  ∃ P : MvPolynomial ℕ (RatFunc E), P ≠ 0 ∧
    MvPolynomial.eval₂ (p2Q_toLaurent E)
      (fun k ↦ HahnSeries.ofPowerSeries ℤ E (spread_iterDeriv k G)) P = 0

/-! ## The series of Appendix I -/

/-- The series `f(t, y₀) = Σ_m B̃_m(y₀) t^m` of (eq:layers) at a point `y₀` of a `ℚ`-algebra;
`B̃_m = isoFld_fieldCoeff m` is the coefficient of `t^m` of the formal reduced pressure
`isoFld_freeEnergy` (variable `0` is `t = μ`, variable `1` is `y = w`). -/
def p2Q_fser (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) : E⟦X⟧ :=
  PowerSeries.mk fun m ↦ Polynomial.aeval y₀ (isoFld_fieldCoeff m)

/-- The generating function `𝓑(ξ, y₀) = Σ_{n ≥ 1} B_n(y₀) ξ^n` of (eq:Bndef); the term
`n = 0` vanishes because `exAE_B 0 = 0`. -/
def p2Q_calB (E : Type*) [CommRing E] (y₀ : E) : E⟦X⟧ :=
  PowerSeries.mk fun n ↦ Polynomial.aeval y₀ (exAE_B n)

/-- The generating function `𝓕(ξ, y₀) = Σ_{n ≥ 1} B_n(y₀) ξ^n / n` of (eq:Bndef). -/
def p2Q_calF (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) : E⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ E (n : ℚ)⁻¹ * Polynomial.aeval y₀ (exAE_B n)

/-- The substitution `ξ = c t/(1+t)²` of (eq:ftransform) (`c = 1 - y`), as a power series in
`t`; `exAA_xi = t/(1+t)² ∈ ℤ⟦t⟧`. -/
def p2Q_xi (E : Type*) [CommRing E] (c : E) : E⟦X⟧ :=
  PowerSeries.C c * exAA_xi.map (Int.castRingHom E)

/-- The moments `m_n(y₀) = 2 ξ₀^n B_n(y₀)`, `ξ₀ = (1 - y₀)/4` (sections, (eq:field)). -/
def p2Q_mom (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) (n : ℕ) : E :=
  2 * (algebraMap ℚ E (1 / 4) * (1 - y₀)) ^ n * Polynomial.aeval y₀ (exAE_B n)

/-- The formal germ at `u = 1` of the kernel `𝒦(y₀, u) = u Σ_{n ≥ 1} m_n(y₀)(1-u²)^{n-1}` of
(eq:regularized-kernel), as a power series in `v = u - 1`:
`(1 + v) Σ_{n ≥ 1} m_n (-v(2+v))^{n-1}`. -/
def p2Q_calK (E : Type*) [CommRing E] [Algebra ℚ E] (y₀ : E) : E⟦X⟧ :=
  (1 + PowerSeries.X) *
    (PowerSeries.mk fun j ↦ p2Q_mom E y₀ (j + 1)).subst
      (-(PowerSeries.X * (2 + PowerSeries.X)) : E⟦X⟧)

/-! ## Series with polynomial `y`-layers -/

/-- The coefficient of `y^s` of `G ∈ k⟦y⟧⟦t⟧` (outer variable `t`), a power series in `t`. -/
def p2Q_layer {k : Type*} [CommRing k] (s : ℕ) (G : (k⟦X⟧)⟦X⟧) : k⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff s (PowerSeries.coeff n G)

/-- The series `g = Σ_s C_s(t) y^s` with polynomial coefficients `C_s ∈ k[t]`, stored in
`k⟦y⟧⟦t⟧`: the coefficient of `t^n y^s` is `[t^n] C_s`. -/
def p2Q_ofLayers {k : Type*} [CommRing k] (C : ℕ → k[X]) : (k⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.mk fun s ↦ (C s).coeff n

/-- The coefficients of the `y^s`-layer. -/
theorem p2Q_coeff_layer {k : Type*} [CommRing k] (s n : ℕ) (G : (k⟦X⟧)⟦X⟧) :
    PowerSeries.coeff n (p2Q_layer s G) = PowerSeries.coeff s (PowerSeries.coeff n G) := by
  rw [p2Q_layer, PowerSeries.coeff_mk]

/-- The `y^s`-layer of `Σ_s C_s(t) y^s` is `C_s`. -/
theorem p2Q_layer_ofLayers {k : Type*} [CommRing k] (C : ℕ → k[X]) (s : ℕ) :
    p2Q_layer s (p2Q_ofLayers C) = (C s : k⟦X⟧) := by
  ext n
  rw [p2Q_coeff_layer, p2Q_ofLayers, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Polynomial.coeff_coe]

/-- Over `ℂ`, `p2Q_DAlg` is the library's `SatisfiesADE`. -/
theorem p2Q_DAlg_complex (G : ℂ⟦X⟧) : p2Q_DAlg G ↔ SatisfiesADE G :=
  Iff.rfl

end

end Ising3D
