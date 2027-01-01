import Ising.Shared.Anisotropic.Reduction.Descent

/-!
# Spreading out, part C: from the jets `G^{(k)}` to the Euler jets `θ^k G`

`X^k G^{(k)} = θ (θ - 1) ⋯ (θ - k + 1) G` for `θ = X d/dX`. Hence a polynomial relation between
the derivatives `G^{(k)}` with coefficients in `A[X]` gives, after multiplication by a power of
`X`, a polynomial relation between the Euler derivatives `θ^k G` (`spread_theta_of_deriv`).

Ingredients:

* `spread_aeval_injective` (**lemma C**): a unitriangular substitution
  `y_k ↦ y_k + r_k(y_0, …, y_{k-1})` is an injective endomorphism of a polynomial ring in the
  variables `y_0, y_1, …`;
* `spread_homog`: weighted homogenisation `Σ_m c_m y^m ↦ Σ_m t^{M - w(m)} c_m y^m`, where
  `w(m) = Σ_k k m_k`;
* `spread_fallForm k`: the linear form `Σ_a s(k, a) y_a`, where
  `x (x - 1) ⋯ (x - k + 1) = Σ_a s(k, a) x^a` (`descPochhammer ℤ k`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {B : Type*} [CommRing B]

/-- The inverse substitution of a unitriangular substitution `y_k ↦ t_k = y_k + r_k`, with
`r_k` a polynomial in `y_0, …, y_{k-1}`: recursively `y_k ↦ y_k - r_k(inverse)`. -/
def spread_triInv (t : ℕ → MvPolynomial ℕ B) : ℕ → MvPolynomial ℕ B
  | k => MvPolynomial.X k - MvPolynomial.aeval (R := B)
      (fun j ↦ if _h : j < k then spread_triInv t j else 0) (t k - MvPolynomial.X k)
termination_by k => k

/-- The inverse substitution undoes `t`. -/
theorem spread_triInv_aeval (t : ℕ → MvPolynomial ℕ B)
    (ht : ∀ k, t k - MvPolynomial.X k ∈ MvPolynomial.supported B (Set.Iio k)) (k : ℕ) :
    MvPolynomial.aeval (R := B) (spread_triInv t) (t k) = MvPolynomial.X k := by
  have h1 : MvPolynomial.aeval (R := B) (fun j ↦ if _h : j < k then spread_triInv t j else 0)
      (t k - MvPolynomial.X k) =
      MvPolynomial.aeval (R := B) (spread_triInv t) (t k - MvPolynomial.X k) := by
    refine MvPolynomial.hom_congr_vars
      (f₁ := (MvPolynomial.aeval (R := B)
        fun j ↦ if _h : j < k then spread_triInv t j else 0).toRingHom)
      (f₂ := (MvPolynomial.aeval (R := B) (spread_triInv t)).toRingHom) ?_ ?_ rfl
    · ext b
      simp
    · intro j hj _
      have hjk : j < k := MvPolynomial.mem_supported.mp (ht k) hj
      simp [hjk]
  have h2 : MvPolynomial.aeval (R := B) (spread_triInv t) (t k) =
      MvPolynomial.aeval (R := B) (spread_triInv t) (MvPolynomial.X k) +
        MvPolynomial.aeval (R := B) (spread_triInv t) (t k - MvPolynomial.X k) := by
    rw [← map_add]
    congr 1
    ring
  rw [h2, ← h1, MvPolynomial.aeval_X]
  conv_lhs => rw [spread_triInv]
  ring

/-- **Lemma C.** A unitriangular substitution `y_k ↦ y_k + r_k(y_0, …, y_{k-1})` is an injective
endomorphism of the polynomial ring. -/
theorem spread_aeval_injective (t : ℕ → MvPolynomial ℕ B)
    (ht : ∀ k, t k - MvPolynomial.X k ∈ MvPolynomial.supported B (Set.Iio k)) :
    Function.Injective (MvPolynomial.aeval (R := B) t) := by
  have h : (MvPolynomial.aeval (R := B) (spread_triInv t)).comp
      (MvPolynomial.aeval (R := B) t) = AlgHom.id B (MvPolynomial ℕ B) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [spread_triInv_aeval t ht k]
  intro p q hpq
  have := congrArg (MvPolynomial.aeval (R := B) (spread_triInv t)) hpq
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, h] at this

/-- The weight `w(m) = Σ_k k m_k` of a monomial in the jet variables. -/
def spread_weight (m : ℕ →₀ ℕ) : ℕ :=
  m.sum fun k e ↦ k * e

/-- Weighted homogenisation: `Σ_m c_m y^m ↦ Σ_m t^{M - w(m)} c_m y^m`. -/
def spread_homog (t : B) (M : ℕ) (P : MvPolynomial ℕ B) : MvPolynomial ℕ B :=
  ∑ m ∈ P.support, MvPolynomial.monomial m (t ^ (M - spread_weight m) * P.coeff m)

/-- The coefficients of the homogenisation. -/
theorem spread_coeff_homog (t : B) (M : ℕ) (P : MvPolynomial ℕ B) (m : ℕ →₀ ℕ) :
    (spread_homog t M P).coeff m = t ^ (M - spread_weight m) * P.coeff m := by
  classical
  rw [spread_homog, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hm
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]

/-- Evaluating the homogenisation at `(t^k z_k)_k` multiplies the value at `(z_k)_k` by `t^M`,
provided `M` bounds the weights of the monomials. -/
theorem spread_eval₂_homog {C : Type*} [CommRing C] (f : B →+* C) (z : ℕ → C) (t : B) (M : ℕ)
    (P : MvPolynomial ℕ B) (hM : ∀ m ∈ P.support, spread_weight m ≤ M) :
    MvPolynomial.eval₂ f (fun k ↦ f t ^ k * z k) (spread_homog t M P) =
      f t ^ M * MvPolynomial.eval₂ f z P := by
  conv_rhs => rw [P.as_sum]
  rw [spread_homog, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
  have hprod : (m.prod fun k e ↦ (f t ^ k * z k) ^ e) =
      f t ^ spread_weight m * m.prod fun k e ↦ z k ^ e := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul, spread_weight, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, map_mul, map_pow]
  have hpow : f t ^ M = f t ^ (M - spread_weight m) * f t ^ spread_weight m := by
    rw [← pow_add, Nat.sub_add_cancel (hM m hm)]
  rw [hpow]
  ring

/-- The linear form `Σ_a s(k, a) y_a` in the jet variables, where
`x (x - 1) ⋯ (x - k + 1) = Σ_a s(k, a) x^a`. -/
def spread_fallForm (k : ℕ) : MvPolynomial ℕ B :=
  ∑ a ∈ Finset.range (k + 1),
    MvPolynomial.C (((descPochhammer ℤ k).coeff a : ℤ) : B) * MvPolynomial.X a

/-- The linear forms `spread_fallForm k` are unitriangular: `y_k` plus a form in the `y_a`,
`a < k`. -/
theorem spread_fallForm_sub_X_mem (k : ℕ) :
    (spread_fallForm k : MvPolynomial ℕ B) - MvPolynomial.X k ∈
      MvPolynomial.supported B (Set.Iio k) := by
  have hk : (descPochhammer ℤ k).coeff k = 1 := by
    have h := (monic_descPochhammer ℤ k).coeff_natDegree
    rwa [descPochhammer_natDegree] at h
  rw [spread_fallForm, Finset.sum_range_succ, hk, Int.cast_one, map_one, one_mul,
    add_sub_cancel_right]
  refine Subalgebra.sum_mem _ fun a ha ↦ ?_
  refine Subalgebra.mul_mem _ ?_ ?_
  · exact Subalgebra.algebraMap_mem _ _
  · exact Algebra.subset_adjoin (Set.mem_image_of_mem _ (Finset.mem_range.mp ha))

/-- The value of the linear form `spread_fallForm k` at a point. -/
theorem spread_eval₂_fallForm {C : Type*} [CommRing C] (f : B →+* C) (z : ℕ → C) (k : ℕ) :
    MvPolynomial.eval₂ f z (spread_fallForm k) =
      ∑ a ∈ Finset.range (k + 1), (((descPochhammer ℤ k).coeff a : ℤ) : C) * z a := by
  rw [spread_fallForm, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X, map_intCast]

variable {A : Type*} [CommRing A]

/-- The coefficients of the `k`-th derivative. -/
theorem spread_coeff_iterDeriv (k n : ℕ) (G : A⟦X⟧) :
    PowerSeries.coeff n (spread_iterDeriv k G) =
      ((n + k).descFactorial k : A) * PowerSeries.coeff (n + k) G := by
  induction k generalizing n with
  | zero => simp [spread_iterDeriv]
  | succ k ih =>
    rw [spread_iterDeriv_succ, PowerSeries.coeff_derivative, ih]
    have h1 : n + 1 + k = n + (k + 1) := by ring
    have h2 : (n + (k + 1)).descFactorial (k + 1) = (n + 1) * (n + (k + 1)).descFactorial k := by
      rw [Nat.descFactorial_succ]
      congr 1
      omega
    rw [h1, h2]
    push_cast
    ring

/-- **`X^k G^{(k)} = θ (θ - 1) ⋯ (θ - k + 1) G`.** -/
theorem spread_X_pow_mul_iterDeriv (k : ℕ) (G : A⟦X⟧) :
    (PowerSeries.X : A⟦X⟧) ^ k * spread_iterDeriv k G =
      ∑ a ∈ Finset.range (k + 1),
        (((descPochhammer ℤ k).coeff a : ℤ) : A⟦X⟧) * spread_iterTheta a G := by
  ext n
  have hR : PowerSeries.coeff n (∑ a ∈ Finset.range (k + 1),
      (((descPochhammer ℤ k).coeff a : ℤ) : A⟦X⟧) * spread_iterTheta a G) =
      (n.descFactorial k : A) * PowerSeries.coeff n G := by
    rw [map_sum]
    have hterm : ∀ a ∈ Finset.range (k + 1), PowerSeries.coeff n
        ((((descPochhammer ℤ k).coeff a : ℤ) : A⟦X⟧) * spread_iterTheta a G) =
        (((descPochhammer ℤ k).coeff a * (n : ℤ) ^ a : ℤ) : A) * PowerSeries.coeff n G := by
      intro a _
      rw [← map_intCast (PowerSeries.C (R := A)), PowerSeries.coeff_C_mul,
        spread_coeff_iterTheta]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Int.cast_sum]
    congr 1
    have heval := Polynomial.eval_eq_sum_range (p := descPochhammer ℤ k) (n : ℤ)
    rw [descPochhammer_natDegree] at heval
    rw [← heval, descPochhammer_eval_eq_descFactorial]
    push_cast
    rfl
  rw [hR, PowerSeries.coeff_X_pow_mul']
  split_ifs with hkn
  · rw [spread_coeff_iterDeriv, Nat.sub_add_cancel hkn]
  · rw [Nat.descFactorial_of_lt (not_le.mp hkn), Nat.cast_zero, zero_mul]

/-- **From derivatives to Euler derivatives.** If a non-zero polynomial with coefficients in
`A[X]` vanishes on the derivatives `G^{(k)}`, then a non-zero polynomial with coefficients in
`A[X]` vanishes on the Euler derivatives `θ^k G`, `θ = X d/dX`. -/
theorem spread_theta_of_deriv [IsDomain A] (G : A⟦X⟧) (P : MvPolynomial ℕ A[X]) (hP : P ≠ 0)
    (h : MvPolynomial.aeval (fun k ↦ spread_iterDeriv k G) P = 0) :
    ∃ P' : MvPolynomial ℕ A[X], P' ≠ 0 ∧
      MvPolynomial.aeval (fun k ↦ spread_iterTheta k G) P' = 0 := by
  set M : ℕ := P.support.sup spread_weight with hM
  refine ⟨MvPolynomial.aeval (R := A[X]) spread_fallForm (spread_homog Polynomial.X M P),
    ?_, ?_⟩
  · obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hP
    have hne : spread_homog Polynomial.X M P ≠ 0 := by
      intro h0
      have := spread_coeff_homog Polynomial.X M P m₀
      rw [h0] at this
      exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hm₀ this.symm
    intro h0
    exact hne (spread_aeval_injective spread_fallForm spread_fallForm_sub_X_mem
      (h0.trans (map_zero _).symm))
  · have hform : ∀ k, MvPolynomial.aeval (fun k ↦ spread_iterTheta k G)
        (spread_fallForm k : MvPolynomial ℕ A[X]) =
        (algebraMap A[X] A⟦X⟧ Polynomial.X) ^ k * spread_iterDeriv k G := by
      intro k
      rw [MvPolynomial.aeval_def, spread_eval₂_fallForm, spread_algebraMap_coe, Polynomial.coe_X,
        spread_X_pow_mul_iterDeriv]
    rw [MvPolynomial.comp_aeval_apply]
    simp only [hform]
    rw [MvPolynomial.aeval_def, spread_eval₂_homog, ← MvPolynomial.aeval_def, h, mul_zero]
    intro m hm
    exact Finset.le_sup (f := spread_weight) hm

end

end Ising3D
