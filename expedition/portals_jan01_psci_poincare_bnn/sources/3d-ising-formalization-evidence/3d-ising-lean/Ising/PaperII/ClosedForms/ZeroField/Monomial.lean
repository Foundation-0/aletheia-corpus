import Ising.PaperII.ClosedForms.ZeroField.Angles

/-!
# Integrands that depend on the angles through one monomial (stage NoGoB, part B3)

An integrand `P` with `m` angles *depends on the angles through one monomial*
(`noGoB_OneMonomial P`) if there is an exponent `v ∈ ℤ^m` such that every monomial `t^e z^d` of
`P` with nonzero coefficient has `d ∈ ℤ v`: then `P(t, z) = Q(t, z^v)` for a polynomial `Q` with
Laurent-polynomial coefficients in ONE angle, and the torus mean of `log P` over the `m` angles
is the single integral `(2π)⁻¹ ∫ log Q(t, e^{iθ}) dθ`.

* `noGoB_oneMonomial_of_involves`: an integrand that involves at most one angle variable
  depends on the angles through one monomial (`v = e_j`, or `v = 0`).
* `noGoB_reduce_oneMonomial`: the reduction to one angle, by the embedding `z ↦ z^v` of
  `noGoB_torusMean_log_mapDomain` (the exponent map `r ↦ r v` is injective for `v ≠ 0`).

Integrands of this kind are exactly those whose set of angle exponents has rank at most one;
the first integrands not covered have two independent angle exponents (double integrals).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

/-- The polynomial `P` (in `n` couplings, with Laurent-polynomial coefficients in `m` angles)
depends on the angles through one monomial `z^v`: every exponent `d` of the angles that occurs
in `P` is an integer multiple of `v`. -/
def noGoB_OneMonomial {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m)) : Prop :=
  ∃ v : Fin m →₀ ℤ, ∀ (e : Fin n →₀ ℕ) (d : Fin m →₀ ℤ),
    (P.coeff e).coeff d ≠ 0 → ∃ r : ℤ, d = r • v

/-- An integrand that involves at most one angle variable depends on the angles through one
monomial: `z_j` if the angle `z_j` is involved, and the trivial monomial if none is. -/
theorem noGoB_oneMonomial_of_involves {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (h1 : ∀ l l' : Fin m, noGoB_Involves P l → noGoB_Involves P l' → l = l') :
    noGoB_OneMonomial P := by
  by_cases h : ∃ j, noGoB_Involves P j
  · obtain ⟨j, hj⟩ := h
    refine ⟨Finsupp.single j 1, fun e d hd ↦ ⟨d j, Finsupp.ext fun l ↦ ?_⟩⟩
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hl : l = j
    · rw [hl, Finsupp.single_eq_same, mul_one]
    · have hdl : d l = 0 := by
        by_contra hne
        exact hl (h1 l j ⟨e, d, hd, hne⟩ hj)
      rw [hdl, Finsupp.single_eq_of_ne hl, mul_zero]
  · refine ⟨0, fun e d hd ↦ ⟨0, Finsupp.ext fun l ↦ ?_⟩⟩
    rw [smul_zero, Finsupp.zero_apply]
    by_contra hne
    exact h ⟨l, e, d, hd, hne⟩

/-- The exponent map `ℤ → ℤ^m`, `r ↦ r v`, of the substitution `z ↦ z^v`. -/
def noGoB_line {m : ℕ} (v : Fin m →₀ ℤ) : (Fin 1 →₀ ℤ) →+ (Fin m →₀ ℤ) :=
  ((smulAddHom ℤ (Fin m →₀ ℤ)).flip v).comp (Finsupp.applyAddHom 0)

/-- The exponent map of `z ↦ z^v` sends `d` to `d_0 v`. -/
theorem noGoB_line_apply {m : ℕ} (v : Fin m →₀ ℤ) (d : Fin 1 →₀ ℤ) :
    noGoB_line v d = d 0 • v := rfl

/-- For `v ≠ 0` the exponent map `r ↦ r v` is injective. -/
theorem noGoB_line_injective {m : ℕ} {v : Fin m →₀ ℤ} (hv : v ≠ 0) :
    Function.Injective (noGoB_line v) := by
  intro d d' h
  have h0 : d 0 = d' 0 := smul_left_injective ℤ hv h
  exact Finsupp.ext fun i ↦ by rw [Subsingleton.elim i 0, h0]

/-- **Reduction to one angle, through one monomial.** If `P` (with `P(0, z) = 1`) depends on its
`m` angles through one monomial `z^v`, there is a polynomial `Q` with Laurent-polynomial
coefficients in one angle, `Q(0, z) = 1`, such that the torus means of `log P` and `log Q`
agree: `P(t, z) = Q(t, z^v)`. -/
theorem noGoB_reduce_oneMonomial {n m : ℕ} (P : MvPolynomial (Fin n) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (h : noGoB_OneMonomial P) :
    ∃ Q : MvPolynomial (Fin n) (onsager_Angle 1), MvPolynomial.constantCoeff Q = 1 ∧
      onsager_torusMean (onsager_log P) = onsager_torusMean (onsager_log Q) := by
  classical
  obtain ⟨v, hv⟩ := h
  by_cases hv0 : v = 0
  · subst hv0
    refine noGoB_reduce_oneAngle P hP fun l l' hl _ ↦ ?_
    obtain ⟨e, d, hd, hdl⟩ := hl
    obtain ⟨r, rfl⟩ := hv e d hd
    rw [smul_zero, Finsupp.zero_apply] at hdl
    exact absurd rfl hdl
  · have hι := noGoB_line_injective hv0
    set Q : MvPolynomial (Fin n) (onsager_Angle 1) := ∑ e ∈ P.support,
      MvPolynomial.monomial e (AddMonoidAlgebra.comapDomain (noGoB_line v) hι (P.coeff e))
      with hQ
    have hmap : MvPolynomial.map (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_line v)) Q = P := by
      rw [hQ, map_sum]
      conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [MvPolynomial.map_monomial, AddMonoidAlgebra.mapDomainRingHom_apply,
        AddMonoidAlgebra.mapDomain_comapDomain]
      intro d hd
      obtain ⟨r, rfl⟩ := hv e d (Finsupp.mem_support_iff.mp hd)
      exact ⟨Finsupp.single 0 r, by rw [noGoB_line_apply, Finsupp.single_eq_same]⟩
    have hQ1 : MvPolynomial.constantCoeff Q = 1 := by
      have h1 := congrArg MvPolynomial.constantCoeff hmap
      rw [MvPolynomial.constantCoeff_map, hP, AddMonoidAlgebra.mapDomainRingHom_apply] at h1
      refine AddMonoidAlgebra.mapDomain_injective hι ?_
      rw [h1]
      exact (map_one (AddMonoidAlgebra.mapDomainRingHom ℂ (noGoB_line v))).symm
    have hmean := noGoB_torusMean_log_mapDomain (noGoB_line v) hι Q hQ1
    rw [hmap] at hmean
    exact ⟨Q, hQ1, hmean⟩

end

end Ising3D
