import Ising.PaperII.ClosedForms.ZeroField.Torus
import Ising.Shared.Arithmetic.MeromorphicFunctions.DifferentialAlgebra

/-!
# Clearing the negative powers of the angle (stage NoGoB, part B2)

A polynomial `P` in one coupling `t` with Laurent-polynomial coefficients in one angle `z`
becomes, after multiplication by a power `z^a`, a polynomial in `z` with polynomial
coefficients in `t`: `z^a P(t, z) = U(t, z)` with `U ∈ ℂ[t][z]` (`noGoB_clear`). The statement
is in the ring `ℂ[z^{±1}]⟦t⟧` of one-variable power series with Laurent-polynomial coefficients,
after renaming the coupling variable of `Fin 1`.

The proof is an induction on `P`: a constant Laurent polynomial is cleared by
`noGoB_clear_laurent`, sums are cleared by the sum of the two exponents, and multiplication by
the coupling variable does not change the exponent.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The power `z^a` of the angle variable is the monomial with exponent `a`. -/
theorem noGoB_z_pow (a : ℕ) :
    noGoB_z ^ a = AddMonoidAlgebra.single (a • Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℂ) := by
  rw [noGoB_z, AddMonoidAlgebra.single_pow, one_pow]

/-- **Clearing a Laurent polynomial.** For every Laurent polynomial `ℓ` in one angle there are
`a` and a polynomial `q` with `z^a ℓ = q(z)`. -/
theorem noGoB_clear_laurent (ℓ : onsager_Angle 1) :
    ∃ (a : ℕ) (q : ℂ[X]),
      noGoB_z ^ a * ℓ = q.eval₂ (algebraMap ℂ (onsager_Angle 1)) noGoB_z := by
  induction ℓ using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a₁, q₁, h₁⟩ := hx
    obtain ⟨a₂, q₂, h₂⟩ := hy
    refine ⟨a₁ + a₂, Polynomial.X ^ a₂ * q₁ + Polynomial.X ^ a₁ * q₂, ?_⟩
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X_pow, ← h₁, ← h₂]
    ring
  | single d c =>
    refine ⟨(d 0).natAbs, Polynomial.monomial ((d 0 + (d 0).natAbs).toNat) c, ?_⟩
    rw [Polynomial.eval₂_monomial, noGoB_z_pow, noGoB_z_pow, AddMonoidAlgebra.coe_algebraMap,
      Function.comp_apply, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, zero_add, one_mul, mul_one]
    congr 1
    refine Finsupp.ext fun i ↦ ?_
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul,
      mul_one]
    have h0 : (0 : ℤ) ≤ d 0 + (d 0).natAbs := by omega
    rw [Int.toNat_of_nonneg h0]
    ring

/-- The substitution `q ↦ q(t, u)` on a constant polynomial `c ∈ ℂ⟦t⟧` extends the coefficients
of `c` to Laurent polynomials. -/
theorem noGoB_evalAt_C (u : onsager_Angle 1) (c : ℂ⟦X⟧) :
    noGoB_evalAt u (Polynomial.C c) = PowerSeries.map (algebraMap ℂ (onsager_Angle 1)) c := by
  rw [noGoB_evalAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

/-- The substitution `q ↦ q(t, u)` sends the variable to `u`. -/
theorem noGoB_evalAt_X (u : onsager_Angle 1) :
    noGoB_evalAt u Polynomial.X = PowerSeries.C u := by
  rw [noGoB_evalAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

/-- For a polynomial `q ∈ ℂ[w]`, viewed as a polynomial with constant coefficients in `t`, the
substitution gives the constant series `q(u)`. -/
theorem noGoB_evalAt_map_C (u : onsager_Angle 1) (q : ℂ[X]) :
    noGoB_evalAt u ((q.map (Polynomial.C (R := ℂ))).map (algebraMap ℂ[X] ℂ⟦X⟧)) =
      PowerSeries.C (q.eval₂ (algebraMap ℂ (onsager_Angle 1)) u) := by
  have h : ((PowerSeries.map (algebraMap ℂ (onsager_Angle 1))).comp
      (algebraMap ℂ[X] ℂ⟦X⟧)).comp (Polynomial.C (R := ℂ)) =
      (PowerSeries.C (R := onsager_Angle 1)).comp (algebraMap ℂ (onsager_Angle 1)) := by
    ext c : 1
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, artMer_algebraMap_eq_coe,
      Polynomial.coe_C, PowerSeries.map_C]
  rw [noGoB_evalAt, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map, Polynomial.eval₂_map, h,
    Polynomial.hom_eval₂]

/-- **Clearing the negative powers of the angle.** For a polynomial `P` in one coupling with
Laurent-polynomial coefficients in one angle there are `a` and `U ∈ ℂ[t][z]` with
`z^a P(t, z) = U(t, z)`. -/
theorem noGoB_clear (P : MvPolynomial (Fin 1) (onsager_Angle 1)) :
    ∃ (a : ℕ) (U : ℂ[X][X]),
      (PowerSeries.C noGoB_z : PowerSeries (onsager_Angle 1)) ^ a *
          MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) (P : onsager_Ser 1 1) =
        noGoB_evalAt noGoB_z (U.map (algebraMap ℂ[X] ℂ⟦X⟧)) := by
  induction P using MvPolynomial.induction_on with
  | C ℓ =>
    obtain ⟨a, q, h⟩ := noGoB_clear_laurent ℓ
    refine ⟨a, q.map (Polynomial.C (R := ℂ)), ?_⟩
    rw [noGoB_evalAt_map_C, ← h, MvPolynomial.coe_C, MvPowerSeries.rename_C, map_mul, map_pow]
    rfl
  | add p q hp hq =>
    obtain ⟨a₁, U₁, h₁⟩ := hp
    obtain ⟨a₂, U₂, h₂⟩ := hq
    refine ⟨a₁ + a₂, Polynomial.X ^ a₂ * U₁ + Polynomial.X ^ a₁ * U₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      map_add, map_mul, map_pow, noGoB_evalAt_X, MvPolynomial.coe_add]
    rw [← h₁, ← h₂]
    ring
  | mul_X p i hp =>
    obtain ⟨a, U, h⟩ := hp
    refine ⟨a, U * Polynomial.C (Polynomial.X : ℂ[X]), ?_⟩
    rw [Polynomial.map_mul, Polynomial.map_C, map_mul, noGoB_evalAt_C, ← h,
      artMer_algebraMap_eq_coe, Polynomial.coe_X, PowerSeries.map_X, MvPolynomial.coe_mul,
      MvPolynomial.coe_X, map_mul, MvPowerSeries.rename_X, mul_assoc]
    rfl

end

end Ising3D
