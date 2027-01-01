import Ising.Shared.HighField.Virial.ExpFormula

/-!
# Restricting a series in independent activities to rays (helper for `combQL_mayer_exp`)

For a finite type `P` and a direction `N : P → ℝ`, the substitution `z_p ↦ N_p X`
(`combQL_mc_line N`) maps `MvPowerSeries P ℚ` to `ℝ⟦X⟧`.

* `combQL_mc_coeff_line`: the coefficient of `X^n` in the image of `f` is
  `Σ_{|e| = n} f_e N^e`, the value at `N` of the degree-`n` homogeneous part of `f`.
* `combQL_mc_line_exp`: the substitution commutes with the exponential of a series without
  constant term.
* `combQL_mc_eq_of_line`: two series whose images agree for every direction `N ∈ ℕ^P` are equal
  (their degree-`n` homogeneous parts are polynomials over `ℚ` agreeing on `ℕ^P`).
-/

open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

/-- The substitution `z_p ↦ N_p X` restricting a series in the variables `z_p`, `p ∈ P`, to
the real ray with direction `N`. -/
noncomputable def combQL_mc_line {P : Type*} (N : P → ℝ) : P → ℝ⟦X⟧ :=
  fun p ↦ PowerSeries.C (N p) * PowerSeries.X

/-- The ray substitution is admissible. -/
theorem combQL_mc_hasSubst_line {P : Type*} [Finite P] (N : P → ℝ) :
    MvPowerSeries.HasSubst (combQL_mc_line N) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro p
  rw [combQL_mc_line, map_mul,
    show MvPowerSeries.constantCoeff (PowerSeries.X : ℝ⟦X⟧) = 0 from
      PowerSeries.constantCoeff_X, mul_zero]

/-- A monomial in the ray substitution is a scaled power of `X`:
`∏_p (N_p X)^{e_p} = (∏_p N_p^{e_p}) X^{|e|}`. -/
theorem combQL_mc_prod_line {P : Type*} [Fintype P] (N : P → ℝ) (e : P →₀ ℕ) :
    (e.prod fun p k ↦ combQL_mc_line N p ^ k) =
      PowerSeries.C (∏ p, N p ^ e p) * PowerSeries.X ^ e.degree := by
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Finsupp.degree_eq_sum,
    ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
  simp only [combQL_mc_line, mul_pow, map_pow]

/-- Coefficients of a series restricted to the ray with direction `N`:
`[X^n] f(N X) = Σ_{|e| = n} f_e N^e`. -/
theorem combQL_mc_coeff_line {P : Type*} [Fintype P] [DecidableEq P] (N : P → ℝ)
    (f : MvPowerSeries P ℚ) (n : ℕ) :
    PowerSeries.coeff n (MvPowerSeries.subst (combQL_mc_line N) f) =
      ∑ e ∈ Finset.univ.finsuppAntidiag n,
        ((MvPowerSeries.coeff e f : ℚ) : ℝ) * ∏ p, N p ^ e p := by
  have hterm : ∀ e : P →₀ ℕ, MvPowerSeries.coeff e f •
      MvPowerSeries.coeff (Finsupp.single () n) (e.prod fun p k ↦ combQL_mc_line N p ^ k) =
      if e.degree = n then ((MvPowerSeries.coeff e f : ℚ) : ℝ) * ∏ p, N p ^ e p else 0 := by
    intro e
    rw [combQL_mc_prod_line]
    change _ • PowerSeries.coeff n _ = _
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs with h1 h2 h2
    · simp [Rat.smul_def]
    · omega
    · omega
    · simp
  change MvPowerSeries.coeff (Finsupp.single () n) _ = _
  rw [MvPowerSeries.coeff_subst (combQL_mc_hasSubst_line N), finsum_congr hterm,
    finsum_eq_sum_of_support_subset (s := Finset.univ.finsuppAntidiag n)]
  · refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum] at he
    simp only [he.1, ↓reduceIte]
  · intro e he
    rw [Function.mem_support] at he
    have h : e.degree = n := by
      by_contra h
      exact he (by simp [h])
    rw [Finset.mem_coe, Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
    exact ⟨h, Finset.subset_univ _⟩

/-- The ray substitution commutes with the exponential of a series without constant term:
`(exp U)(N X) = exp (U(N X))`. -/
theorem combQL_mc_line_exp {P : Type*} [Fintype P] (N : P → ℝ) {U : MvPowerSeries P ℚ}
    (hU : MvPowerSeries.constantCoeff U = 0) :
    MvPowerSeries.subst (combQL_mc_line N) ((PowerSeries.exp ℚ).subst U) =
      (PowerSeries.exp ℝ).subst (MvPowerSeries.subst (combQL_mc_line N) U) := by
  have hh : PowerSeries.HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hq : PowerSeries.HasSubst (MvPowerSeries.subst (combQL_mc_line N) U) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero
      (MvPowerSeries.constantCoeff_subst_eq_zero (combQL_mc_hasSubst_line N) (fun p ↦ ?_) hU)
    rw [combQL_mc_line, map_mul,
      show MvPowerSeries.constantCoeff (PowerSeries.X : ℝ⟦X⟧) = 0 from
        PowerSeries.constantCoeff_X, mul_zero]
  rw [PowerSeries.subst_def, MvPowerSeries.subst_comp_subst_apply
    (a := fun _ : Unit ↦ U) (PowerSeries.hasSubst_iff.mp hh) (combQL_mc_hasSubst_line N),
    ← PowerSeries.map_exp (algebraMap ℚ ℝ), PowerSeries.map_algebraMap_eq_subst_X,
    PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.X' hq, PowerSeries.subst_X hq]
  rfl

/-- **A series is determined by its restrictions to the rays with directions in `ℕ^P`.**
The degree-`n` homogeneous part of `A - B` is a polynomial over `ℚ` whose value at `N ∈ ℕ^P` is
the coefficient of `X^n` of the difference of the restrictions; a polynomial vanishing on the
product of infinite sets `ℕ^P` is zero. -/
theorem combQL_mc_eq_of_line {P : Type*} [Fintype P] {A B : MvPowerSeries P ℚ}
    (h : ∀ N : P → ℕ, MvPowerSeries.subst (combQL_mc_line fun p ↦ (N p : ℝ)) A =
      MvPowerSeries.subst (combQL_mc_line fun p ↦ (N p : ℝ)) B) : A = B := by
  classical
  ext e
  let Q : MvPowerSeries P ℚ → MvPolynomial P ℚ := fun S ↦
    ∑ e' ∈ Finset.univ.finsuppAntidiag e.degree,
      MvPolynomial.monomial e' (MvPowerSeries.coeff e' S)
  have hQ : ∀ S, (Q S).coeff e = MvPowerSeries.coeff e S := by
    intro S
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    have he : e ∈ Finset.univ.finsuppAntidiag e.degree := by
      rw [Finset.mem_finsuppAntidiag, ← Finsupp.degree_eq_sum]
      exact ⟨rfl, Finset.subset_univ _⟩
    rw [Finset.sum_ite_eq']
    simp only [he, ↓reduceIte]
  have heval : ∀ (S : MvPowerSeries P ℚ) (N : P → ℕ),
      ((MvPolynomial.eval (fun p ↦ (N p : ℚ)) (Q S) : ℚ) : ℝ) =
        PowerSeries.coeff e.degree
          (MvPowerSeries.subst (combQL_mc_line fun p ↦ (N p : ℝ)) S) := by
    intro S N
    rw [combQL_mc_coeff_line]
    simp only [Q, map_sum, MvPolynomial.eval_monomial, Rat.cast_sum]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    push_cast
    rfl
  have hQAB : Q A = Q B := by
    refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → ℚ))
      (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
    choose N hN using fun p ↦ hx p (Set.mem_univ p)
    obtain rfl : x = fun p ↦ (N p : ℚ) := funext fun p ↦ (hN p).symm
    exact Rat.cast_injective ((heval A N).trans
      ((congrArg (PowerSeries.coeff e.degree) (h N)).trans (heval B N).symm))
  rw [← hQ A, ← hQ B, hQAB]

end Ising3D
