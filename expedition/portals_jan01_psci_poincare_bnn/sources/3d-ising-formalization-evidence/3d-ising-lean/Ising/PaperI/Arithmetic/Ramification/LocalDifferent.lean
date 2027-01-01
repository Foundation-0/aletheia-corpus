import Ising.PaperI.Arithmetic.Ramification.LocalPlace
import Ising.PaperI.Arithmetic.Ramification.LocalDifferentDerivative

/-!
# Stage L2 of `lem:local`: the different bounds `v(dw/dt)` from below

For a uniformiser `t` of `E` write `w = a² + b² t` (`combRD_loc_pbasis`); then `b² = dw/dt` is
the derivative of `w` for the derivation `∂_t (a² + b² t) = b²` of `E` (char. 2, `p`-basis
`{t}`). The manuscript's proof of `lem:local` (l.3188-3194) uses `δ = v(dw/dt)`; the proof of
`CombRDLocHasse.lean` only needs the inequality `δ ≥ v(dw/dt)`, i.e. `v_P(b²) ≥ exp(-δ)`.

Locked statements:
* `combRD_loc_monogenic`: `O_E = 𝕆[θ]` for some `θ` (Serre, *Local Fields*, III §6 Prop. 12:
  residue extension separable);
* `combRD_loc_different_eq`: then `𝔇(O_E/𝕆) = (Q'(θ))`, `Q` the minimal polynomial of `θ`;
* `combRD_loc_delta_ge`: `exp(-δ) ≤ v_P(b²)`.

Route. Monogenic (`CombRDLocDiffMono.lean`): the residue field `O_E/P` is finite
(`Module.Finite.of_restrictScalars_finite`); a lift `α` of a generator of its cyclic unit group
(order `m = q - 1`, so `m α^(m-1)` is a unit) satisfies `α^m ≡ 1 (mod P)`; replacing `α` by
`α + t` if `v(α^m - 1) ≥ 2` makes `π = θ^m - 1` a uniformiser; then every `u ∈ O_E` is congruent
to an element of `𝕆[θ]` modulo `P^e = w O_E` (`π`-adic digits `0` or `θ^n`), and Nakayama
(`Submodule.le_of_le_smul_of_le_jacobson`) gives `O_E = 𝕆[θ]`. Different:
`conductor_mul_differentIdeal` with conductor `⊤` (`E = 𝕃[θ]` by localisation). Lower bound
(`CombRDLocDiffDer.lean`): `∂_t (a² + b² t) = b²` is a derivation of `E` with `∂_t t = 1`,
`∂_t O_E ⊆ O_E` and `∂_t 𝕆 ⊆ b² O_E` (`q = A² + w B²` gives `∂_t q = B² b²`), hence an
`𝕆`-derivation `D : O_E → O_E/(b²)`; with `t = R(θ)`, `Q'(θ) = Q'(θ) R'(θ) Dθ = R'(θ) D(Q(θ))
= 0` in `O_E/(b²)`, so `b² ∣ Q'(θ)` and `δ = v(Q'(θ)) ≥ v(b²)` (no case distinction needed).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Polynomial

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **Monogenic ring of integers**: `O_E = 𝔽₂[[w]][θ]` for some `θ ∈ O_E`. -/
theorem combRD_loc_monogenic :
    ∃ θ : ↥(combRD_OE E), Algebra.adjoin 𝕆 {θ} = ⊤ :=
  combRD_locDiff_monogenic E

/-- **The different of a monogenic `O_E`** (Stichtenoth Thm. 3.5.10 / Prop. 3.5.12):
`𝔇(O_E/𝔽₂[[w]]) = (Q'(θ))`. -/
theorem combRD_loc_different_eq (θ : ↥(combRD_OE E)) (hθ : Algebra.adjoin 𝕆 {θ} = ⊤) :
    differentIdeal 𝕆 ↥(combRD_OE E) = Ideal.span {aeval θ (derivative (minpoly 𝕆 θ))} := by
  have h := conductor_mul_differentIdeal 𝕆 𝕃 E θ (combRD_locDiff_adjoin_field E θ hθ)
  rwa [conductor_eq_top_of_adjoin_eq_top hθ, Ideal.top_mul] at h

/-- **`δ ≥ v(dw/dt)`** (l.3189): for a uniformiser `t` and `w = a² + b² t`,
`exp(-δ) ≤ v_P(b²)`. -/
theorem combRD_loc_delta_ge (P : HeightOneSpectrum ↥(combRD_OE E)) {t a b : E}
    (ht : P.valuation E t = WithZero.exp (-1))
    (hw : algebraMap 𝕃 E combRD_ww = a ^ 2 + b ^ 2 * t) :
    WithZero.exp (-(combRD_locDelta E P : ℤ)) ≤ P.valuation E (b ^ 2) := by
  obtain ⟨θ, hθ⟩ := combRD_loc_monogenic E
  have hwO : algebraMap 𝕃 E combRD_ww ∈ combRD_OE E := by
    rw [← combRD_locDiff_algebraMap_X]
    exact Subalgebra.algebraMap_mem _ _
  have hb2 : b ^ 2 ∈ combRD_OE E := by
    rw [← combRD_locDiff_dt_eq E P ht hw]
    exact combRD_locDiff_dt_mem E P ht hwO
  set β : ↥(combRD_OE E) := ⟨b ^ 2, hb2⟩
  have hβ : ∀ q : 𝕆, combRD_locDiff_dO E P ht (algebraMap 𝕆 _ q) ∈ Ideal.span {β} := by
    intro q
    obtain ⟨c, hc, hdc⟩ := combRD_locDiff_dt_base E P ht hw q
    rw [Ideal.mem_span_singleton']
    exact ⟨⟨c, hc⟩, Subtype.ext (by
      simp only [combRD_locDiff_dO, MulMemClass.coe_mul]
      rw [mul_comm]
      exact hdc.symm)⟩
  have hkey := combRD_locDiff_key E P ht β hβ θ hθ
  have hdiff := combRD_loc_different_eq E θ hθ
  have hfin : FiniteMultiplicity P.asIdeal (differentIdeal 𝕆 ↥(combRD_OE E)) := by
    refine FiniteMultiplicity.of_not_isUnit ?_ ?_
    · rw [Ideal.isUnit_iff]
      exact P.isPrime.ne_top
    · rw [hdiff, ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
      exact combRD_locDiff_derivative_ne_zero E θ
  by_contra hlt
  rw [not_le, ← combRD_locDiff_intVal E P β] at hlt
  have h1 : P.intValuation β ≤ WithZero.exp (-((combRD_locDelta E P + 1 : ℕ) : ℤ)) := by
    have := combRD_locDiff_le_of_lt_exp hlt
    push_cast
    convert this using 2
    ring
  rw [HeightOneSpectrum.intValuation_le_pow_iff_dvd] at h1
  have h2 : Ideal.span {β} ∣ differentIdeal 𝕆 ↥(combRD_OE E) := by
    rw [hdiff, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hkey
  have := hfin.pow_dvd_iff_le_multiplicity.mp (h1.trans h2)
  unfold combRD_locDelta combRD_diffExp at this
  omega

end

end Ising3D
