import Ising.PaperII.ClosedForms.Frobenius.Shift

/-!
# Stage NoGoC, part C-e: an integer symbol as an ordinary polynomial

A symbol `P(t, z)` is a polynomial in the coupling `t` whose coefficients are Laurent
polynomials in `m` angles. If its coefficients are integers and `P(0, z) = 1`, every monomial
`t^a z^b` of `P` has `a ≥ 1` or `(a, b) = (0, 0)`, so for `d` large `b_i + d a ≥ 0` on all of
them, and `P` is the image of an ordinary polynomial `Q ∈ ℤ[X_0, …, X_m]` under

* `noGoC_beta m d`: the ring homomorphism `X_0 ↦ t z^{(-d, …, -d)}`, `X_{i+1} ↦ z_i`.

The constant term in the angles of the coefficient of `tⁿ` in `β(G)` is the coefficient of
`X^{(n, dn, …, dn)}` in `G` (`noGoC_beta_coeff`), and every integer symbol with `P(0, z) = 1` is
`β(Q)` for some `d` and some `Q` with `Q(0) = 1` (`noGoC_exists_lift`).

Both follow from the image of a monomial, `β(c X^μ) = c t^{μ_0} z^τ` with
`τ_i = μ_{i+1} - d μ_0` (`noGoC_tau`, `noGoC_beta_monomial`): the exponent `μ` is
`(n, dn, …, dn)` exactly when `μ_0 = n` and `τ = 0` (`noGoC_eq_diag_iff`), and a monomial
`a t^{e_0} z^b` with `b_i + d e_0 ≥ 0` is the image of `a X_0^{e_0} ∏ X_{i+1}^{b_i + d e_0}`
(`noGoC_beta_lift_monomial`).
-/

set_option autoImplicit false

namespace Ising3D

/-- The exponent `(-d, …, -d) ∈ ℤ^m`. -/
noncomputable def noGoC_negDiag (m d : ℕ) : Fin m →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ -(d : ℤ)

/-- The ring homomorphism `ℤ[X_0, …, X_m] → ℂ[z^{±1}][t]` with `X_0 ↦ t z^{(-d, …, -d)}` and
`X_{i+1} ↦ z_i`: it undoes the substitution `t = X_0 (X_1 ⋯ X_m)^d`. -/
noncomputable def noGoC_beta (m d : ℕ) :
    MvPolynomial (Fin (m + 1)) ℤ →+* MvPolynomial (Fin 1) (onsager_Angle m) :=
  MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial (Fin 1) (onsager_Angle m)))
    (Fin.cons
      (MvPolynomial.C (AddMonoidAlgebra.single (noGoC_negDiag m d) (1 : ℂ)) * MvPolynomial.X 0)
      fun i : Fin m ↦ MvPolynomial.C (AddMonoidAlgebra.single (Finsupp.single i (1 : ℤ)) (1 : ℂ)))

/-- The angle exponent `(μ_{i+1} - d μ_0)_i` of the image of `X^μ` under `noGoC_beta m d`. -/
noncomputable def noGoC_tau (m d : ℕ) (μ : Fin (m + 1) →₀ ℕ) : Fin m →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin m ↦ (μ i.succ : ℤ) - (d : ℤ) * (μ 0 : ℤ)

/-- The entries of the angle exponent `(μ_{i+1} - d μ_0)_i`. -/
theorem noGoC_tau_apply (m d : ℕ) (μ : Fin (m + 1) →₀ ℕ) (i : Fin m) :
    noGoC_tau m d μ i = (μ i.succ : ℤ) - (d : ℤ) * (μ 0 : ℤ) :=
  rfl

/-- The image of a monomial: `β(c X^μ) = c t^{μ_0} z^τ` with `τ_i = μ_{i+1} - d μ_0`. -/
theorem noGoC_beta_monomial (m d : ℕ) (μ : Fin (m + 1) →₀ ℕ) (c : ℤ) :
    noGoC_beta m d (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial (Finsupp.single 0 (μ 0))
        (AddMonoidAlgebra.single (noGoC_tau m d μ) (c : ℂ)) := by
  have hc : (Int.castRingHom (MvPolynomial (Fin 1) (onsager_Angle m))) c =
      MvPolynomial.C (AddMonoidAlgebra.single 0 (c : ℂ)) := by
    rw [eq_intCast, ← AddMonoidAlgebra.intCast_def, map_intCast]
  have hτ : 0 + ((∑ i : Fin m, μ i.succ • Finsupp.single i (1 : ℤ)) + μ 0 • noGoC_negDiag m d) =
      noGoC_tau m d μ := by
    ext j
    rw [noGoC_tau_apply]
    simp only [Finsupp.smul_single, mul_one, noGoC_negDiag, zero_add,
      Finsupp.coe_add, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finsupp.coe_equivFunOnFinite_symm,
      nsmul_eq_mul, Pi.add_apply, Finset.sum_apply, Finsupp.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.mul_apply, Pi.natCast_apply, mul_neg]
    ring
  rw [noGoC_beta, MvPolynomial.eval₂Hom_monomial,
    Finsupp.prod_fintype _ _ (fun i ↦ pow_zero _), Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [mul_pow, ← MvPolynomial.C_pow, AddMonoidAlgebra.single_pow]
  simp only [← MvPolynomial.C_pow, AddMonoidAlgebra.single_pow, ← map_prod,
    AddMonoidAlgebra.prod_single, one_pow, Finset.prod_const_one]
  rw [hc, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one, mul_comm _
    (MvPolynomial.C _), MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial,
    AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, hτ, mul_one, mul_one]

/-- An exponent `μ` is `(n, dn, …, dn)` exactly when `μ_0 = n` and its angle exponent
`(μ_{i+1} - d μ_0)_i` vanishes. -/
theorem noGoC_eq_diag_iff (m d : ℕ) (μ : Fin (m + 1) →₀ ℕ) (n : ℕ) :
    μ = noGoC_diag m d n ↔ μ 0 = n ∧ noGoC_tau m d μ = 0 := by
  constructor
  · rintro rfl
    refine ⟨noGoC_diag_zero m d n, ?_⟩
    ext i
    rw [noGoC_tau_apply, noGoC_diag_zero, noGoC_diag_succ, Finsupp.zero_apply, Nat.cast_mul,
      sub_self]
  · rintro ⟨h0, hτ⟩
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [noGoC_diag_zero, h0]
    · have h := DFunLike.congr_fun hτ j
      rw [noGoC_tau_apply, Finsupp.zero_apply, h0, sub_eq_zero] at h
      rw [noGoC_diag_succ]
      exact_mod_cast h

/-- The constant term in the angles of the coefficient of `tⁿ` in `β(G)` is the coefficient of
`X^{(n, dn, …, dn)}` in `G`. -/
theorem noGoC_beta_coeff (m d : ℕ) (G : MvPolynomial (Fin (m + 1)) ℤ) (n : ℕ) :
    ((noGoC_beta m d G).coeff (Finsupp.single 0 n)).coeff 0 =
      ((G.coeff (noGoC_diag m d n) : ℤ) : ℂ) := by
  induction G using MvPolynomial.induction_on' with
  | monomial μ c =>
    classical
    rw [noGoC_beta_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    by_cases hμ : μ = noGoC_diag m d n
    · obtain ⟨h0, hτ⟩ := (noGoC_eq_diag_iff m d μ n).1 hμ
      rw [ite_eq_left (by rw [h0]), ite_eq_left hμ, hτ, AddMonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    · rw [ite_eq_right hμ, Int.cast_zero]
      by_cases h0 : μ 0 = n
      · have hτ : noGoC_tau m d μ ≠ 0 := fun h ↦ hμ ((noGoC_eq_diag_iff m d μ n).2 ⟨h0, h⟩)
        rw [ite_eq_left (by rw [h0]), AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hτ.symm]
      · rw [ite_eq_right fun h ↦ h0 (Finsupp.single_injective 0 h), AddMonoidAlgebra.coeff_zero,
          Finsupp.zero_apply]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add]

/-- A monomial `a t^{e_0} z^b` with `b_i + d e_0 ≥ 0` for all `i` is the image under
`noGoC_beta m d` of the ordinary monomial `a X_0^{e_0} ∏ X_{i+1}^{b_i + d e_0}`. -/
theorem noGoC_beta_lift_monomial (m d : ℕ) (e : Fin 1 →₀ ℕ) (b : Fin m →₀ ℤ) (a : ℤ)
    (h : ∀ i, 0 ≤ b i + (d : ℤ) * (e 0 : ℤ)) :
    noGoC_beta m d (MvPolynomial.monomial (Finsupp.cons (e 0)
      (Finsupp.equivFunOnFinite.symm fun i ↦ (b i + (d : ℤ) * (e 0 : ℤ)).toNat)) a) =
      MvPolynomial.monomial e (AddMonoidAlgebra.single b (a : ℂ)) := by
  have he : Finsupp.single 0 (e 0) = e :=
    Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hτ : noGoC_tau m d (Finsupp.cons (e 0)
      (Finsupp.equivFunOnFinite.symm fun i ↦ (b i + (d : ℤ) * (e 0 : ℤ)).toNat)) = b := by
    ext i
    rw [noGoC_tau_apply, Finsupp.cons_zero, Finsupp.cons_succ,
      Finsupp.equivFunOnFinite_symm_apply_apply, Int.toNat_of_nonneg (h i), add_sub_cancel_right]
  rw [noGoC_beta_monomial, hτ, Finsupp.cons_zero, he]

/-- Every integer symbol in one coupling with `P(0, z) = 1` is the image under `noGoC_beta m d`,
for some `d`, of an ordinary polynomial `Q` with integer coefficients and `Q(0) = 1`. -/
theorem noGoC_exists_lift {m : ℕ} (P : MvPolynomial (Fin 1) (onsager_Angle m))
    (hP : MvPolynomial.constantCoeff P = 1) (hInt : noGoC_IntSym P) :
    ∃ (d : ℕ) (Q : MvPolynomial (Fin (m + 1)) ℤ),
      MvPolynomial.constantCoeff Q = 1 ∧ noGoC_beta m d Q = P := by
  have hP0 : P.coeff 0 = 1 := hP
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ∀ e ∈ P.support, ∀ b ∈ (P.coeff e).coeff.support, ∀ i : Fin m,
      (b i).natAbs ≤ d := by
    refine ⟨∑ e ∈ P.support, ∑ b ∈ (P.coeff e).coeff.support, ∑ i, (b i).natAbs,
      fun e he b hb i ↦ ?_⟩
    calc (b i).natAbs ≤ ∑ i, (b i).natAbs :=
          Finset.single_le_sum (f := fun i ↦ (b i).natAbs) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
      _ ≤ ∑ b ∈ (P.coeff e).coeff.support, ∑ i, (b i).natAbs :=
          Finset.single_le_sum (f := fun b : Fin m →₀ ℤ ↦ ∑ i, (b i).natAbs)
            (fun _ _ ↦ Nat.zero_le _) hb
      _ ≤ _ :=
          Finset.single_le_sum
            (f := fun e ↦ ∑ b ∈ (P.coeff e).coeff.support, ∑ i, (b i).natAbs)
            (fun _ _ ↦ Nat.zero_le _) he
  have hpos : ∀ e ∈ P.support, ∀ b ∈ (P.coeff e).coeff.support, ∀ i : Fin m,
      0 ≤ b i + (d : ℤ) * (e 0 : ℤ) := by
    intro e he b hb i
    by_cases h0 : e 0 = 0
    · have he0 : e = 0 := Finsupp.ext fun j ↦ by rw [Subsingleton.elim j 0, h0, Finsupp.zero_apply]
      rw [he0, hP0, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single] at hb
      have hb0 : b = 0 := Finset.mem_singleton.1 (Finsupp.support_single_subset hb)
      rw [hb0, h0, Finsupp.zero_apply, Nat.cast_zero, mul_zero, add_zero]
    · have h1 : (1 : ℤ) ≤ (e 0 : ℤ) := by omega
      have h2 : ((b i).natAbs : ℤ) ≤ (d : ℤ) := by exact_mod_cast hd e he b hb i
      have h3 : -((b i).natAbs : ℤ) ≤ b i := by omega
      nlinarith [mul_nonneg (Int.natCast_nonneg d) (sub_nonneg.2 h1)]
  have hmem : P ∈ (noGoC_beta m d).range := by
    rw [MvPolynomial.as_sum P]
    refine Subring.sum_mem _ fun e he ↦ ?_
    rw [← AddMonoidAlgebra.sum_coeff_single (P.coeff e), Finsupp.sum, map_sum]
    refine Subring.sum_mem _ fun b hb ↦ ?_
    obtain ⟨a, ha⟩ := hInt e b
    rw [ha]
    exact ⟨_, noGoC_beta_lift_monomial m d e b a (hpos e he b hb)⟩
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨d, Q, ?_, hQ⟩
  have h := noGoC_beta_coeff m d Q 0
  rw [hQ, Finsupp.single_zero, noGoC_diag_eq_zero, hP0, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
  rw [MvPolynomial.constantCoeff_eq]
  exact_mod_cast h.symm

end Ising3D
