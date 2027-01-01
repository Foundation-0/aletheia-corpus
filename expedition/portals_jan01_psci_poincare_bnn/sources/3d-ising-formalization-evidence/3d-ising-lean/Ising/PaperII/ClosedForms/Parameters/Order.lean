import Ising.PaperII.ClosedForms.Parameters.Isotropic
import Ising.Shared.Arithmetic.Independence.Main
import Ising.Shared.Isotropic.Partition.NonHolonomicity
import Ising.Shared.Arithmetic.Integrality.GaussCongruence

/-!
# The no-go theorem, stage A6: an order lower bound on the isotropic zero-field line

The isotropic zero-field pressure is the one case that the no-go theorem leaves open: a closed
form of Onsager type would make it D-finite. What can be proved today about that case is a
lower bound for the order. The library proves that `z, F, F', F''` are algebraically
independent over `ℂ`, and likewise `z, P, P', P''` (`artIndep_main`, Theorem `thm:indep` of the
combined manuscript; `z = tanh K`, `F(z) = p(z²)`, `P = ln 2 - (3/2) ln(1 - z²) + F`). Hence:

* `noGoA_NoOrderTwo f`: `f` satisfies no linear differential equation of order at most two
  with polynomial coefficients, homogeneous or inhomogeneous: `a_0 f + a_1 f' + a_2 f'' = b`
  with `a_0, a_1, a_2, b ∈ ℂ[z]` forces `a_0 = a_1 = a_2 = b = 0`;
* `noGoA_artIndepF_noOrderTwo`, `noGoA_artIndepP_noOrderTwo`: this holds for `F` and for `P`
  (the library objects `artIndepF`, `artIndepP`);
* `noGoA_isoPressure_noOrderTwo`: it holds for the power series attached to the isotropic
  pressure series `onsager_isoPressureSeries` of the Onsager files, which is `P`
  (`noGoA_rename_isoPressure_artIndepP`; the variable is `z = tanh K` in both);
* `noGoA_isotropicSeries_noOrderTwo`: it holds for `p(t)` itself, `t = tanh² K` (an equation
  of order at most two for `p` in `t` gives one for `F(z) = p(z²)` in `z`); this improves
  `isotropicSeries_no_annihilator_of_order_le_one` from order one to order two;
* `noGoA_not_annOrderLE_two`, `noGoA_order_ge_three`: in the vocabulary of `CombQINonhol.lean`,
  no nonzero annihilator of order at most two (`¬ combQI_AnnOrderLE f 2`): every nonzero
  annihilating operator has a nonzero coefficient in some order `i ≥ 3`;
* `noGoA_iso_onsager_order`: IF the isotropic zero-field pressure series is of Onsager type,
  then it is D-finite and its minimal annihilating order is at least `3`, and the same holds
  for `p(t)`.

The bound does not exclude the open case: the corresponding series of the square-lattice
model, which has Onsager's closed form, is D-finite of finite order.
-/

set_option autoImplicit false

open scoped PowerSeries Polynomial

namespace Ising3D

/-- `f` satisfies no linear differential equation of order at most two with polynomial
coefficients, homogeneous or inhomogeneous: whenever `a_0 f + a_1 f' + a_2 f'' = b` with
polynomials `a_0, a_1, a_2, b ∈ ℂ[z]`, all four polynomials vanish. -/
def noGoA_NoOrderTwo (f : ℂ⟦X⟧) : Prop :=
  ∀ a₀ a₁ a₂ b : ℂ[X],
    (a₀ : ℂ⟦X⟧) * f + (a₁ : ℂ⟦X⟧) * PowerSeries.derivative f +
        (a₂ : ℂ⟦X⟧) * PowerSeries.derivative (PowerSeries.derivative f) = (b : ℂ⟦X⟧) →
      a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b = 0

/-- A polynomial evaluated at the variable of `ℂ⟦z⟧` is its image in `ℂ⟦z⟧`. -/
theorem noGoA_aeval_X_eq_coe (p : ℂ[X]) :
    Polynomial.aeval (PowerSeries.X : ℂ⟦X⟧) p = (p : ℂ⟦X⟧) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.coe_add]
  | monomial n c =>
    rw [Polynomial.aeval_monomial, Polynomial.coe_monomial]
    ext m
    rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, PowerSeries.coeff_monomial]
    split_ifs <;> simp

/-- **Algebraic independence excludes order two.** If `z, f, f', f''` are algebraically
independent over `ℂ`, then `f` satisfies no linear differential equation of order at most two
with polynomial coefficients, homogeneous or inhomogeneous. -/
theorem noGoA_noOrderTwo_of_algebraicIndependent {f : ℂ⟦X⟧}
    (hf : AlgebraicIndependent ℂ ![(PowerSeries.X : ℂ⟦X⟧), f, PowerSeries.derivative f,
      PowerSeries.derivative (PowerSeries.derivative f)]) : noGoA_NoOrderTwo f := by
  intro a₀ a₁ a₂ b h
  set x : Fin 4 → ℂ⟦X⟧ := ![(PowerSeries.X : ℂ⟦X⟧), f, PowerSeries.derivative f,
    PowerSeries.derivative (PowerSeries.derivative f)] with hx
  set Q : MvPolynomial (Fin 4) ℂ :=
    Polynomial.aeval (MvPolynomial.X 0) a₀ * MvPolynomial.X 1 +
      Polynomial.aeval (MvPolynomial.X 0) a₁ * MvPolynomial.X 2 +
      Polynomial.aeval (MvPolynomial.X 0) a₂ * MvPolynomial.X 3 -
      Polynomial.aeval (MvPolynomial.X 0) b with hQ
  have hcoe : ∀ p : ℂ[X], MvPolynomial.aeval x
      (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) p) = (p : ℂ⟦X⟧) := by
    intro p
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, ← noGoA_aeval_X_eq_coe]
    rfl
  have hQx : MvPolynomial.aeval x Q = 0 := by
    rw [hQ, map_sub, map_add, map_add, map_mul, map_mul, map_mul, hcoe, hcoe, hcoe, hcoe,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, sub_eq_zero]
    exact h
  have hQ0 : Q = 0 := hf.eq_zero_of_aeval_eq_zero Q hQx
  have hev : ∀ y₁ y₂ y₃ : ℂ[X], a₀ * y₁ + a₁ * y₂ + a₂ * y₃ - b = 0 := by
    intro y₁ y₂ y₃
    have hy : ∀ p : ℂ[X], MvPolynomial.aeval (![Polynomial.X, y₁, y₂, y₃] : Fin 4 → ℂ[X])
        (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) p) = p := by
      intro p
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact Polynomial.aeval_X_left_apply p
    have h1 := congrArg
      (MvPolynomial.aeval (![Polynomial.X, y₁, y₂, y₃] : Fin 4 → ℂ[X])) hQ0
    rw [hQ, map_sub, map_add, map_add, map_mul, map_mul, map_mul, hy, hy, hy, hy,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_zero] at h1
    exact h1
  have hb : b = 0 := by
    have := hev 0 0 0
    simpa using this
  have h0 : a₀ = 0 := by
    have := hev 1 0 0
    simpa [hb] using this
  have h1 : a₁ = 0 := by
    have := hev 0 1 0
    simpa [hb] using this
  have h2 : a₂ = 0 := by
    have := hev 0 0 1
    simpa [hb] using this
  exact ⟨h0, h1, h2, hb⟩

/-- **No equation of order at most two for `F`.** The reduced free energy `F(z) = p(z²)`
(`artIndepF`) satisfies no linear differential equation of order at most two with polynomial
coefficients, homogeneous or inhomogeneous. -/
theorem noGoA_artIndepF_noOrderTwo : noGoA_NoOrderTwo artIndepF :=
  noGoA_noOrderTwo_of_algebraicIndependent artIndep_main.2.2.1

/-- **No equation of order at most two for `P`.** The pressure
`P = ln 2 - (3/2) ln(1 - z²) + F` (`artIndepP`) satisfies no linear differential equation of
order at most two with polynomial coefficients, homogeneous or inhomogeneous. -/
theorem noGoA_artIndepP_noOrderTwo : noGoA_NoOrderTwo artIndepP :=
  noGoA_noOrderTwo_of_algebraicIndependent artIndep_main.2.2.2

/-- **Bridge.** The power series attached to the isotropic pressure series of the Onsager
files is the pressure `P = artIndepP` (both in the variable `z = tanh K`). -/
theorem noGoA_rename_isoPressure_artIndepP :
    MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries = artIndepP :=
  noGoA_rename_isoPressure

/-- **No equation of order at most two for the isotropic pressure series.** -/
theorem noGoA_isoPressure_noOrderTwo :
    noGoA_NoOrderTwo (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) := by
  rw [noGoA_rename_isoPressure_artIndepP]
  exact noGoA_artIndepP_noOrderTwo

/-! ## Transport to `p(t)`, `t = z²` -/

/-- The derivative of `g(z²)` is `2 z g'(z²)`. -/
theorem noGoA_derivative_expand_two (g : ℂ⟦X⟧) :
    PowerSeries.derivative (PowerSeries.expand 2 two_ne_zero g) =
      PowerSeries.C (2 : ℂ) *
        (PowerSeries.X * PowerSeries.expand 2 two_ne_zero (PowerSeries.derivative g)) := by
  have h := X_mul_derivative_expand 2 two_ne_zero g
  rw [map_mul, PowerSeries.expand_X] at h
  refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℂ)) ?_
  rw [h, show ((2 : ℕ) : ℂ⟦X⟧) = PowerSeries.C (2 : ℂ) by rw [map_ofNat]; rfl]
  ring

/-- The image in `ℂ⟦z⟧` of the polynomial `a(z²)` is the expansion of the image of `a`. -/
theorem noGoA_coe_expand_two (a : ℂ[X]) :
    ((Polynomial.expand ℂ 2 a : ℂ[X]) : ℂ⟦X⟧) =
      PowerSeries.expand 2 two_ne_zero (a : ℂ⟦X⟧) := by
  ext n
  rw [Polynomial.coeff_coe, Polynomial.coeff_expand two_pos, PowerSeries.coeff_expand,
    Polynomial.coeff_coe]

/-- **Transport along `t = z²`.** If `g(z²)` satisfies no linear differential equation of order
at most two with polynomial coefficients, then neither does `g(t)`: from
`a_0 g + a_1 g' + a_2 g'' = b` one gets, for `f(z) = g(z²)`,
`4z³ a_0(z²) f + (2z² a_1(z²) - a_2(z²)) f' + z a_2(z²) f'' = 4z³ b(z²)`. -/
theorem noGoA_noOrderTwo_of_expand {g : ℂ⟦X⟧}
    (h : noGoA_NoOrderTwo (PowerSeries.expand 2 two_ne_zero g)) : noGoA_NoOrderTwo g := by
  intro a₀ a₁ a₂ b hrel
  have hE := congrArg (PowerSeries.expand 2 two_ne_zero) hrel
  rw [map_add, map_add, map_mul, map_mul, map_mul, ← noGoA_coe_expand_two,
    ← noGoA_coe_expand_two, ← noGoA_coe_expand_two, ← noGoA_coe_expand_two] at hE
  have hd2 : PowerSeries.derivative (PowerSeries.derivative
      (PowerSeries.expand 2 two_ne_zero g)) =
      PowerSeries.C (2 : ℂ) * (PowerSeries.X * (PowerSeries.C (2 : ℂ) * (PowerSeries.X *
        PowerSeries.expand 2 two_ne_zero
          (PowerSeries.derivative (PowerSeries.derivative g)))) +
        PowerSeries.expand 2 two_ne_zero (PowerSeries.derivative g)) := by
    rw [noGoA_derivative_expand_two, ← PowerSeries.smul_eq_C_mul, Derivation.map_smul,
      Derivation.leibniz, noGoA_derivative_expand_two, PowerSeries.derivative_X,
      PowerSeries.smul_eq_C_mul, smul_eq_mul, smul_eq_mul, mul_one]
  have key := h (Polynomial.C 2 * Polynomial.C 2 * Polynomial.X ^ 3 * Polynomial.expand ℂ 2 a₀)
    (Polynomial.C 2 * Polynomial.X ^ 2 * Polynomial.expand ℂ 2 a₁ - Polynomial.expand ℂ 2 a₂)
    (Polynomial.X * Polynomial.expand ℂ 2 a₂)
    (Polynomial.C 2 * Polynomial.C 2 * Polynomial.X ^ 3 * Polynomial.expand ℂ 2 b) (by
      rw [hd2, noGoA_derivative_expand_two]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_X,
        Polynomial.coe_C]
      linear_combination
        (PowerSeries.C (2 : ℂ) * PowerSeries.C (2 : ℂ) * (PowerSeries.X : ℂ⟦X⟧) ^ 3) * hE)
  obtain ⟨k0, k1, k2, k3⟩ := key
  have hX : (Polynomial.X : ℂ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hC : (Polynomial.C (2 : ℂ) : ℂ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr two_ne_zero
  have e2 : a₂ = 0 := by
    rcases mul_eq_zero.mp k2 with h2 | h2
    · exact absurd h2 hX
    · exact (Polynomial.expand_eq_zero two_pos).mp h2
  have e1 : a₁ = 0 := by
    rw [e2, map_zero, sub_zero] at k1
    rcases mul_eq_zero.mp k1 with h1 | h1
    · exact absurd h1 (mul_ne_zero hC (pow_ne_zero 2 hX))
    · exact (Polynomial.expand_eq_zero two_pos).mp h1
  have e0 : a₀ = 0 := by
    rcases mul_eq_zero.mp k0 with h0 | h0
    · exact absurd h0 (mul_ne_zero (mul_ne_zero hC hC) (pow_ne_zero 3 hX))
    · exact (Polynomial.expand_eq_zero two_pos).mp h0
  have e3 : b = 0 := by
    rcases mul_eq_zero.mp k3 with h3 | h3
    · exact absurd h3 (mul_ne_zero (mul_ne_zero hC hC) (pow_ne_zero 3 hX))
    · exact (Polynomial.expand_eq_zero two_pos).mp h3
  exact ⟨e0, e1, e2, e3⟩

/-- **No equation of order at most two for `p`.** The isotropic reduced pressure series
`p(t)`, `t = tanh² K`, satisfies no linear differential equation of order at most two with
polynomial coefficients, homogeneous or inhomogeneous. -/
theorem noGoA_isotropicSeries_noOrderTwo :
    noGoA_NoOrderTwo (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) := by
  refine noGoA_noOrderTwo_of_expand ?_
  rw [← PowerSeries.map_expand]
  exact noGoA_artIndepF_noOrderTwo

/-! ## Orders of annihilating operators -/

/-- A series without equation of order at most two has no nonzero annihilator of order at most
two, in the vocabulary of `CombQINonhol.lean`. -/
theorem noGoA_not_annOrderLE_two {f : ℂ⟦X⟧} (h : noGoA_NoOrderTwo f) :
    ¬ combQI_AnnOrderLE f 2 := by
  rintro ⟨a, ha, hsupp, hsum⟩
  have hsub : a.support ⊆ Finset.range 3 := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hsupp i hi))
  rw [Finsupp.sum, Finset.sum_subset hsub (fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, zero_smul]), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hsum
  simp only [Function.iterate_zero, id, Function.iterate_succ, Function.comp_apply,
    hasseObs_smul_eq_mul] at hsum
  obtain ⟨h0, h1, h2, -⟩ := h (a 0) (a 1) (a 2) 0 (by rw [hsum, Polynomial.coe_zero])
  apply ha
  ext i : 1
  by_cases hi : i ∈ a.support
  · have hle := hsupp i hi
    interval_cases i
    · rw [h0, Finsupp.coe_zero, Pi.zero_apply]
    · rw [h1, Finsupp.coe_zero, Pi.zero_apply]
    · rw [h2, Finsupp.coe_zero, Pi.zero_apply]
  · rw [Finsupp.notMem_support_iff.mp hi, Finsupp.coe_zero, Pi.zero_apply]

/-- **Order at least three.** If `f` has no equation of order at most two, every nonzero
operator `Σ_i a_i(z) (d/dz)^i` with polynomial coefficients annihilating `f` has a nonzero
coefficient `a_i` with `i ≥ 3`. -/
theorem noGoA_order_ge_three {f : ℂ⟦X⟧} (h : noGoA_NoOrderTwo f) (a : ℕ →₀ ℂ[X]) (ha : a ≠ 0)
    (hsum : (a.sum fun i c ↦ c • iterDeriv i f) = 0) : ∃ i ∈ a.support, 3 ≤ i := by
  by_contra hno
  refine noGoA_not_annOrderLE_two h ⟨a, ha, fun i hi ↦ ?_, hsum⟩
  by_contra hi2
  exact hno ⟨i, hi, by omega⟩

/-- **Minimal order at least three.** A D-finite series without equation of order at most two
has a minimal annihilating order, and it is at least `3`. -/
theorem noGoA_minOrder_ge_three {f : ℂ⟦X⟧} (h : noGoA_NoOrderTwo f) (hD : IsDFinite f) :
    ∃ m, 3 ≤ m ∧ combQI_IsMinOrder f m := by
  classical
  have hex : ∃ m, combQI_AnnOrderLE f m := (combQI_isDFinite_iff_annOrder f).mp hD
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun k hk ↦ Nat.find_min hex hk⟩
  by_contra hlt
  have h2 : Nat.find hex ≤ 2 := by omega
  obtain ⟨a, ha, hsupp, hsum⟩ := Nat.find_spec hex
  exact noGoA_not_annOrderLE_two h ⟨a, ha, fun i hi ↦ (hsupp i hi).trans h2, hsum⟩

/-! ## Summary -/

/-- **Order lower bound on the isotropic zero-field line (unconditional).** None of the
reduced free energy `F(z) = p(z²)`, the pressure `P(z)`, the isotropic pressure series of the
Onsager files (which is `P`) and the series `p(t)` satisfies a linear differential equation of
order at most two with polynomial coefficients, homogeneous or inhomogeneous; in particular
none of them has a nonzero annihilator of order at most two. -/
theorem noGoA_iso_order_bound :
    noGoA_NoOrderTwo artIndepF ∧ noGoA_NoOrderTwo artIndepP ∧
      noGoA_NoOrderTwo
        (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
      noGoA_NoOrderTwo (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
      ¬ combQI_AnnOrderLE artIndepF 2 ∧ ¬ combQI_AnnOrderLE artIndepP 2 ∧
      ¬ combQI_AnnOrderLE
        (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) 2 ∧
      ¬ combQI_AnnOrderLE (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) 2 :=
  ⟨noGoA_artIndepF_noOrderTwo, noGoA_artIndepP_noOrderTwo, noGoA_isoPressure_noOrderTwo,
    noGoA_isotropicSeries_noOrderTwo, noGoA_not_annOrderLE_two noGoA_artIndepF_noOrderTwo,
    noGoA_not_annOrderLE_two noGoA_artIndepP_noOrderTwo,
    noGoA_not_annOrderLE_two noGoA_isoPressure_noOrderTwo,
    noGoA_not_annOrderLE_two noGoA_isotropicSeries_noOrderTwo⟩

/-- **An Onsager-type formula on the isotropic line has order at least three.** If the
isotropic zero-field pressure series `ψ(z)`, `z = tanh K`, is of Onsager type, then it is
D-finite and its minimal annihilating order is at least `3`; and the series `p(t)`,
`t = tanh² K`, is D-finite with minimal annihilating order at least `3`. -/
theorem noGoA_iso_onsager_order (h : OnsagerType onsager_isoPressureSeries) :
    IsDFinite (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) ∧
      (∃ m, 3 ≤ m ∧ combQI_IsMinOrder
        (MvPowerSeries.rename (fun _ : Fin 1 ↦ ()) onsager_isoPressureSeries) m) ∧
      IsDFinite (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) ∧
      ∃ m, 3 ≤ m ∧ combQI_IsMinOrder (PowerSeries.map (algebraMap ℚ ℂ) isotropicSeries) m :=
  ⟨noGoA_isDFinite_of_type h,
    noGoA_minOrder_ge_three noGoA_isoPressure_noOrderTwo (noGoA_isDFinite_of_type h),
    onsager_isDFinite_of_isoType h,
    noGoA_minOrder_ge_three noGoA_isotropicSeries_noOrderTwo (onsager_isDFinite_of_isoType h)⟩

end Ising3D
