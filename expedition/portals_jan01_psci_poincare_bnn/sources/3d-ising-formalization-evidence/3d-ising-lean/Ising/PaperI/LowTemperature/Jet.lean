import Ising.Shared.LowTemperature.Expansion.Corollary
import Ising.PaperI.Isotropic.Independence.Minor

/-!
# Jet monomials: differential relations as linear dependences (audit entry LSp, first step)

`manuscript/ising_obstructions_combined.tex`, l.1329-1333 (proof of Corollary `lt:cor:slices`):

> Clear the `V` denominators of a hypothetical differential relation after specialization. It
> becomes a complex linear dependence among a finite set of distinct expressions
> `V^i ∏_{j=0}^r (δ^j 𝓕(Q₀, V))^{e_j}`. […] grouping a putative dependence by the multi-index
> `(e_0, …, e_r)` would give a polynomial relation among the jets […]; distinct powers of `V`
> cannot cancel a nonzero coefficient polynomial.

This file makes the dictionary precise for a power series `F ∈ A⟦V⟧` over any commutative ring
`A`, with `θ = V d/dV` (`spread_iterTheta`).

* `combQ2L_jetMonomial F (i, e) = V^i ∏_j (θ^j F)^{e_j}`: the expressions of the tex, indexed by
  `i : ℕ` and a finitely supported multi-index `e : ℕ →₀ ℕ` (all orders `r` at once; a "finite
  set of distinct expressions" is a finite set of indices).
* `combQ2L_jetPoly c = Σ_{(i, e)} c_{i,e} V^i Y^e ∈ A[V][Y_0, Y_1, …]`: the polynomial with the
  given coefficients; every polynomial is of this form exactly once
  (`combQ2L_jetPoly_coeff`, `combQ2L_jetPoly_surjective`, `combQ2L_jetPoly_eq_zero`), and its
  value on the jets is the linear combination of the expressions (`combQ2L_aeval_jetPoly`).
* `combQ2L_linearIndependent_iff`: the expressions are linearly independent over `A` if and
  only if no nonzero polynomial with coefficients in `A[V]` vanishes on the jets `θ^j F`.
* `combQ2L_ADEEuler_iff`: over `ℂ`, an algebraic differential equation for `F` over `ℂ(V)` is
  the same as a linear dependence among the expressions.
* `combQ2L_jetMonomial_map`: the expressions commute with a change of the coefficient ring
  ("evaluation commutes with coefficient extraction", l.1335).
* `combQ2L_linearIndependent_of_minor`: if a full-size minor of the coefficient matrix of
  finitely many series over a ring `R` has nonzero image under `φ : R → K`, `K` a field, the
  images of the series are linearly independent over `K` (the last step of the finite-minor
  argument, for an arbitrary specialisation `φ`).
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {A : Type*} [CommRing A]

/-- The expression `V^i ∏_j (θ^j F)^{e_j}` of the Euler jets of `F ∈ A⟦V⟧`, `θ = V d/dV`,
indexed by `m = (i, e)`. -/
def combQ2L_jetMonomial (F : A⟦X⟧) (m : ℕ × (ℕ →₀ ℕ)) : A⟦X⟧ :=
  PowerSeries.X ^ m.1 * m.2.prod fun j e ↦ spread_iterTheta j F ^ e

/-- The constant expression (`i = 0`, `e = 0`) is `1`. -/
theorem combQ2L_jetMonomial_zero (F : A⟦X⟧) : combQ2L_jetMonomial F (0, 0) = 1 := by
  simp [combQ2L_jetMonomial]

/-- The expressions commute with a change of the coefficient ring: the image of
`V^i ∏_j (θ^j F)^{e_j}` under `ψ` (applied to every coefficient) is the expression of `ψ(F)`. -/
theorem combQ2L_jetMonomial_map {B : Type*} [CommRing B] (ψ : A →+* B) (F : A⟦X⟧)
    (m : ℕ × (ℕ →₀ ℕ)) :
    PowerSeries.map ψ (combQ2L_jetMonomial F m) =
      combQ2L_jetMonomial (PowerSeries.map ψ F) m := by
  rw [combQ2L_jetMonomial, combQ2L_jetMonomial, map_mul, map_pow, PowerSeries.map_X,
    map_finsuppProd]
  simp only [map_pow, spread_iterTheta_map]

/-- The polynomial `Σ_{(i, e)} c_{i,e} V^i Y^e` in the jet variables `Y_0, Y_1, …` with
coefficients in `A[V]`. -/
def combQ2L_jetPoly (c : (ℕ × (ℕ →₀ ℕ)) →₀ A) : MvPolynomial ℕ A[X] :=
  c.sum fun m a ↦ MvPolynomial.monomial m.2 (Polynomial.monomial m.1 a)

/-- The coefficient of `V^i Y^e` in `combQ2L_jetPoly c` is `c (i, e)`. -/
theorem combQ2L_jetPoly_coeff (c : (ℕ × (ℕ →₀ ℕ)) →₀ A) (m : ℕ × (ℕ →₀ ℕ)) :
    ((combQ2L_jetPoly c).coeff m.2).coeff m.1 = c m := by
  classical
  rw [combQ2L_jetPoly, Finsupp.sum, MvPolynomial.coeff_sum, Polynomial.finsetSum_coeff]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro x _ hne
    by_cases h2 : x.2 = m.2
    · have h1 : x.1 ≠ m.1 := fun h ↦ hne (Prod.ext h h2)
      simp [h2, Polynomial.coeff_monomial, h1]
    · simp [h2]
  · intro h
    simp [Finsupp.notMem_support_iff.1 h]

/-- Every polynomial in the jet variables with coefficients in `A[V]` is `Σ c_{i,e} V^i Y^e`
for a finitely supported family of coefficients. -/
theorem combQ2L_jetPoly_surjective (P : MvPolynomial ℕ A[X]) :
    ∃ c : (ℕ × (ℕ →₀ ℕ)) →₀ A, combQ2L_jetPoly c = P := by
  classical
  refine ⟨Finsupp.onFinset (P.support.biUnion fun e ↦ (P.coeff e).support.image fun i ↦ (i, e))
    (fun m ↦ (P.coeff m.2).coeff m.1) ?_, ?_⟩
  · intro m hm
    rw [Finset.mem_biUnion]
    refine ⟨m.2, MvPolynomial.mem_support_iff.2 fun h0 ↦ hm ?_, Finset.mem_image.2
      ⟨m.1, Polynomial.mem_support_iff.2 hm, rfl⟩⟩
    rw [h0, Polynomial.coeff_zero]
  · refine MvPolynomial.ext _ _ fun e ↦ ?_
    ext i
    rw [combQ2L_jetPoly_coeff _ (i, e)]
    rfl

/-- The family of coefficients of the zero polynomial is zero. -/
theorem combQ2L_jetPoly_eq_zero {c : (ℕ × (ℕ →₀ ℕ)) →₀ A} (h : combQ2L_jetPoly c = 0) :
    c = 0 := by
  ext m
  rw [← combQ2L_jetPoly_coeff c m, h]
  simp

/-- The value of `Σ c_{i,e} V^i Y^e` on the Euler jets of `F` is the linear combination
`Σ c_{i,e} · V^i ∏_j (θ^j F)^{e_j}` of the expressions. -/
theorem combQ2L_aeval_jetPoly (F : A⟦X⟧) (c : (ℕ × (ℕ →₀ ℕ)) →₀ A) :
    MvPolynomial.aeval (fun k ↦ spread_iterTheta k F) (combQ2L_jetPoly c) =
      Finsupp.linearCombination A (combQ2L_jetMonomial F) c := by
  rw [combQ2L_jetPoly, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, spread_algebraMap_coe, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X,
    combQ2L_jetMonomial, PowerSeries.smul_eq_C_mul]
  ring

/-- **Relations among the jets are linear dependences among the expressions** (l.1329-1333).
The expressions `V^i ∏_j (θ^j F)^{e_j}` are linearly independent over `A` if and only if no
nonzero polynomial in the jet variables with coefficients in `A[V]` vanishes on the Euler jets
`θ^j F`: a dependence, grouped by the multi-index `e`, is such a polynomial, and distinct powers
of `V` do not cancel. -/
theorem combQ2L_linearIndependent_iff (F : A⟦X⟧) :
    LinearIndependent A (combQ2L_jetMonomial F) ↔
      ∀ P : MvPolynomial ℕ A[X],
        MvPolynomial.aeval (fun k ↦ spread_iterTheta k F) P = 0 → P = 0 := by
  rw [linearIndependent_iff]
  constructor
  · intro h P hP
    obtain ⟨c, rfl⟩ := combQ2L_jetPoly_surjective P
    rw [combQ2L_aeval_jetPoly] at hP
    rw [h c hP]
    simp [combQ2L_jetPoly]
  · intro h c hc
    rw [← combQ2L_aeval_jetPoly] at hc
    exact combQ2L_jetPoly_eq_zero (h _ hc)

/-- **A differential relation is a complex linear dependence** (l.1329-1331): a power series
`S ∈ ℂ⟦V⟧` satisfies an algebraic differential equation over `ℂ(V)` (Euler form, `V`
denominators cleared) if and only if the expressions `V^i ∏_j (θ^j S)^{e_j}` are linearly
dependent over `ℂ`. -/
theorem combQ2L_ADEEuler_iff (S : ℂ⟦X⟧) :
    lowTC_SatisfiesADEEuler S ↔ ¬ LinearIndependent ℂ (combQ2L_jetMonomial S) := by
  rw [combQ2L_linearIndependent_iff, lowTC_SatisfiesADEEuler]
  constructor
  · rintro ⟨P, hP0, hP⟩ h
    exact hP0 (h P hP)
  · intro h
    by_contra hcon
    exact h fun P hP ↦ by_contra fun hP0 ↦ hcon ⟨P, hP0, hP⟩

/-- **A nonzero minor excludes the specialised relation** (l.1335). Let `g_1, …, g_n` be power
series over a commutative ring `R`, `r_1, …, r_n` row indices and
`Δ = det ([V^{r_a}] g_k)_{a,k} ∈ R`. If `φ : R → K` is a ring homomorphism to a field with
`φ(Δ) ≠ 0`, the series `φ(g_k)` (`φ` applied to every coefficient) are linearly independent over
`K`, i.e. no relation holds among them, with arbitrary coefficients in `K`. -/
theorem combQ2L_linearIndependent_of_minor {R K : Type*} [CommRing R] [Field K] (φ : R →+* K)
    {n : ℕ} (g : Fin n → R⟦X⟧) (r : Fin n → ℕ)
    (h : φ (Matrix.of fun a k ↦ PowerSeries.coeff (r a) (g k)).det ≠ 0) :
    LinearIndependent K fun k ↦ PowerSeries.map φ (g k) := by
  classical
  set M : Matrix (Fin n) (Fin n) R := Matrix.of fun a k ↦ PowerSeries.coeff (r a) (g k) with hM
  have hdet : (φ.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact h
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (φ.mapMatrix M).mulVec c = 0 := by
    funext a
    have h1 := congrArg (PowerSeries.coeff (r a)) hc
    rw [map_sum, map_zero] at h1
    rw [Pi.zero_apply, ← h1, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, mul_comm]
    rfl
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
  exact fun k ↦ congrFun hc0 k

end

end Ising3D
