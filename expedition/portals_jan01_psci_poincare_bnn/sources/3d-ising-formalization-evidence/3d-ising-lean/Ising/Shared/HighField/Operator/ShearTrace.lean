import Ising.Shared.Foundations.Prelude

/-!
# AOO construction, stage S8: the trace of a matrix power as a sum over closed paths

For a square matrix `T` over a commutative semiring, `(T ^ m) a b` is the sum over the paths
`a = g₀, g₁, …, g_m = b` of the products `∏ T (g_k) (g_{k+1})`, and the trace of `T ^ M` is the
sum over the cyclic paths `f : ℤ/M → ι` of `∏_k T (f k) (f (k + 1))`.
-/

namespace Ising3D

/-- Entries of a matrix power as a sum over open paths:
`(T ^ m) a b = Σ_g ∏_k T (g k) (g (k + 1))`, over the paths `g : {0, …, m} → ι` with `g 0 = a`
and `g m = b`. -/
theorem aooShear_pow_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) (m : ℕ) (a b : ι) :
    (T ^ m) a b = ∑ g : Fin (m + 1) → ι,
      if g 0 = a ∧ g (Fin.last m) = b then ∏ k : Fin m, T (g k.castSucc) (g k.succ)
      else 0 := by
  induction m generalizing a with
  | zero =>
    rw [pow_zero, Matrix.one_apply, ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp only [Equiv.funUnique_symm_apply, Fin.last_zero, uniqueElim_const,
      Finset.univ_eq_empty, Finset.prod_empty]
    by_cases hab : a = b
    · subst hab
      simp
    · simp only [hab, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      refine ite_eq_right_iff.2 ?_
      rintro ⟨rfl, rfl⟩
      exact absurd rfl hab
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv fun _ ↦ ι).sum_comp,
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, ← Fin.succ_last, Fin.cons_succ,
      Fin.prod_univ_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
    have h1 : ∀ c : ι, ∀ g : Fin (m + 1) → ι,
        (if c = a ∧ g (Fin.last m) = b then
          T c (g 0) * ∏ k : Fin m, T (g k.castSucc) (g k.succ) else 0) =
        if c = a then (if g (Fin.last m) = b then
          T a (g 0) * ∏ k : Fin m, T (g k.castSucc) (g k.succ) else 0) else 0 := by
      intro c g
      by_cases hc : c = a
      · subst hc
        simp
      · simp [hc]
    simp only [h1, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    by_cases hg : g (Fin.last m) = b
    · simp [hg]
    · simp [hg]

/-- The trace of a matrix power as a sum over closed paths indexed by `Fin (m + 1)` with its
cyclic successor: `tr (T ^ (m + 1)) = Σ_f ∏_k T (f k) (f (k + 1))`. -/
theorem aooShear_trace_pow_fin {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) (m : ℕ) :
    (T ^ (m + 1)).trace = ∑ f : Fin (m + 1) → ι, ∏ k : Fin (m + 1), T (f k) (f (k + 1)) := by
  rw [Matrix.trace, pow_succ]
  simp only [Matrix.diag_apply, Matrix.mul_apply, aooShear_pow_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Fin (m + 1) → ι)))]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.coeSucc_eq_succ, Fin.last_add_one]
  rw [Finset.sum_eq_single (f (Fin.last m)), Finset.sum_eq_single (f 0)]
  · simp
  · intro c _ hc
    simp [Ne.symm hc]
  · simp
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    simp [Ne.symm hc]
  · simp

/-- The trace of a matrix power as a sum over closed paths indexed by `ℤ/M`:
`tr (T ^ M) = Σ_f ∏_k T (f k) (f (k + 1))`, the sum over all `f : ℤ/M → ι`. -/
theorem aooShear_trace_pow_zmod {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (T : Matrix ι ι R) (M : ℕ) [NeZero M] :
    (T ^ M).trace = ∑ f : ZMod M → ι, ∏ k : ZMod M, T (f k) (f (k + 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact aooShear_trace_pow_fin T m

end Ising3D
