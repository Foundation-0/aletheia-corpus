import Ising.Shared.Isotropic.Partition.EisensteinPolynomial

/-!
# Weierstrass factorisation of a polynomial over `ℂ⟦t⟧` (stage NoGoB, part B2)

Let `V ∈ ℂ⟦t⟧[z]` be a polynomial in `z` with power-series coefficients whose reduction modulo
`t` is `z^a`. Then `V = f · B` in `ℂ⟦t⟧[z]` with `f` monic of degree `a`, `f ≡ z^a (mod t)` (the
factor carrying the `a` roots that vanish at `t = 0`), and `B` a polynomial.

The proof applies Mathlib's Weierstrass preparation theorem over the complete local ring
`ℂ⟦t⟧` to `V`, viewed as a power series in `z`: `V = f · h` with `f` distinguished and `h` a
unit power series; dividing `V` by the monic `f` as polynomials and using the uniqueness of
Weierstrass division shows that `h` is a polynomial.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- A power series over `ℂ` lies in the maximal ideal `(t)` of `ℂ⟦t⟧` exactly when its constant
coefficient vanishes. -/
theorem noGoB_factor_mem_maximalIdeal (x : ℂ⟦X⟧) :
    x ∈ IsLocalRing.maximalIdeal ℂ⟦X⟧ ↔ PowerSeries.constantCoeff x = 0 := by
  rw [PowerSeries.maximalIdeal_eq_span_X, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- If `V ≡ z^a (mod t)`, then `V`, viewed as a power series in `z`, has a reduction modulo `t`
of order exactly `a`. -/
theorem noGoB_factor_order (V : Polynomial ℂ⟦X⟧) (a : ℕ)
    (hV : V.map (PowerSeries.constantCoeff (R := ℂ)) = Polynomial.X ^ a) :
    (PowerSeries.map (IsLocalRing.residue ℂ⟦X⟧) (V : PowerSeries ℂ⟦X⟧)).order = a := by
  have hc : ∀ i, PowerSeries.constantCoeff (V.coeff i) = if i = a then 1 else 0 := by
    intro i
    have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff i) hV
    simpa [Polynomial.coeff_map, Polynomial.coeff_X_pow] using h
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Ne, IsLocalRing.residue_eq_zero_iff,
      noGoB_factor_mem_maximalIdeal, hc a]
    simp
  · rw [PowerSeries.coeff_map, Polynomial.coeff_coe, IsLocalRing.residue_eq_zero_iff,
      noGoB_factor_mem_maximalIdeal, hc i]
    simp [hi.ne]

/-- **Weierstrass factorisation in `ℂ⟦t⟧[z]`.** If the reduction modulo `t` of `V ∈ ℂ⟦t⟧[z]` is
`z^a`, then `V = f · B` with `f` monic of degree `a` whose lower coefficients vanish at `t = 0`,
and `B ∈ ℂ⟦t⟧[z]`. -/
theorem noGoB_factor (V : Polynomial ℂ⟦X⟧) (a : ℕ)
    (hV : V.map (PowerSeries.constantCoeff (R := ℂ)) = Polynomial.X ^ a) :
    ∃ f B : Polynomial ℂ⟦X⟧, f.Monic ∧ f.natDegree = a ∧
      (∀ i < a, PowerSeries.constantCoeff (f.coeff i) = 0) ∧ V = f * B := by
  have := combQ2X_we_isAdicComplete (k := ℂ)
  have hord := noGoB_factor_order V a hV
  have hne : PowerSeries.map (IsLocalRing.residue ℂ⟦X⟧) (V : PowerSeries ℂ⟦X⟧) ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.order_zero] at hord
    exact ENat.top_ne_natCast a hord
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hne
  have hfm := H.isDistinguishedAt.monic
  have hfd : f.natDegree = a := by
    rw [H.natDegree_eq_toNat_order_map, hord, ENat.toNat_natCast]
  have hdiv := H.isDistinguishedAt.isWeierstrassDivisorAt'
  have hfo : f.natDegree = (PowerSeries.map (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal ℂ⟦X⟧)) (f : PowerSeries ℂ⟦X⟧)).order.toNat :=
    congr($(H.isDistinguishedAt.coe_natDegree_eq_order_map (f : PowerSeries ℂ⟦X⟧) 1
      (by rw [PowerSeries.constantCoeff_one, ← Ideal.ne_top_iff_one]
          exact Ideal.IsMaximal.ne_top inferInstance) (by simp)).toNat)
  have hR : (V %ₘ f).degree < (PowerSeries.map (Ideal.Quotient.mk
      (IsLocalRing.maximalIdeal ℂ⟦X⟧)) (f : PowerSeries ℂ⟦X⟧)).order.toNat := by
    rw [← hfo, ← Polynomial.degree_eq_natDegree hfm.ne_zero]
    exact Polynomial.degree_modByMonic_lt V hfm
  have hdivision := Polynomial.modByMonic_add_div V f
  have heq : (f : PowerSeries ℂ⟦X⟧) * (h - ((V /ₘ f : Polynomial ℂ⟦X⟧) : PowerSeries ℂ⟦X⟧)) =
      ((V %ₘ f : Polynomial ℂ⟦X⟧) : PowerSeries ℂ⟦X⟧) := by
    have h1 := congrArg (fun p : Polynomial ℂ⟦X⟧ ↦ (p : PowerSeries ℂ⟦X⟧)) hdivision
    simp only [Polynomial.coe_add, Polynomial.coe_mul] at h1
    rw [mul_sub, ← H.eq_mul, ← h1]
    ring
  obtain ⟨-, hR0⟩ := hdiv.eq_zero_of_mul_eq hR heq
  refine ⟨f, V /ₘ f, hfm, hfd, fun i hi ↦ ?_, ?_⟩
  · rw [← noGoB_factor_mem_maximalIdeal]
    exact H.isDistinguishedAt.mem (hfd ▸ hi)
  · rw [hR0, zero_add] at hdivision
    exact hdivision.symm

end

end Ising3D
