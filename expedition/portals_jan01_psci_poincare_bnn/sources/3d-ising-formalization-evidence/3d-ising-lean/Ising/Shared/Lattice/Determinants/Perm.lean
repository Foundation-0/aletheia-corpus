import Ising.Shared.Foundations.Prelude

/-!
# Determinants in characteristic two: permutation and involution expansions

Over a commutative ring of characteristic two the signs in the Leibniz formula disappear, so the
determinant of a square matrix `M` indexed by a finite type is the unsigned sum
`∑ σ, ∏ i, M (σ i) i` over all permutations (`evenDet_det_eq_sum_perm`).

If `M` is symmetric, the permutations `σ` and `σ⁻¹` have the same weight, so all permutations
with `σ⁻¹ ≠ σ` cancel in pairs and only the involutions survive (`evenDet_det_eq_sum_invol`).
If moreover the diagonal of `M` vanishes, an involution with a fixed point has weight zero and
only the fixed-point-free involutions survive (`evenDet_det_eq_sum_fpf`).

These are the determinant-side inputs of the characteristic-two identity for the even-subgraph
enumerator (`EvenDetMain`) and of the "determinant = square of the hafnian" statement
(`EvenDetHaf`).
-/

open Finset

namespace Ising3D

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R] [CharP R 2]

/-- In characteristic two the image of a sign `±1` in the ring is `1`. -/
theorem evenDet_sign_cast (u : ℤˣ) : ((u : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or u with h | h
  · simp [h]
  · simp [h, CharTwo.neg_eq]

/-- In characteristic two the determinant is the unsigned sum over all permutations:
`det M = ∑ σ, ∏ i, M (σ i) i`. -/
theorem evenDet_det_eq_sum_perm (M : Matrix n n R) :
    M.det = ∑ σ : Equiv.Perm n, ∏ i, M (σ i) i := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [evenDet_sign_cast, one_mul]

omit [Fintype n] [DecidableEq n] in
/-- A permutation equal to its own inverse squares to the identity: `σ (σ i) = i`. -/
theorem evenDet_perm_apply_apply {σ : Equiv.Perm n} (h : σ⁻¹ = σ) (i : n) : σ (σ i) = i := by
  have h' : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
  rwa [h] at h'

/-- In characteristic two the determinant of a symmetric matrix is the sum of the weights
`∏ i, M (σ i) i` over the involutions `σ` only: the permutations `σ ≠ σ⁻¹` cancel in pairs
`{σ, σ⁻¹}` because the two weights agree by symmetry. -/
theorem evenDet_det_eq_sum_invol (M : Matrix n n R) (hM : M.IsSymm) :
    M.det = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n ↦ σ⁻¹ = σ), ∏ i, M (σ i) i := by
  rw [evenDet_det_eq_sum_perm,
    ← Finset.sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm n ↦ σ⁻¹ = σ)]
  have h0 : ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n ↦ ¬ σ⁻¹ = σ), ∏ i, M (σ i) i = 0 := by
    refine Finset.sum_involution (fun σ _ ↦ σ⁻¹) ?_ ?_ ?_ ?_
    · intro σ _
      have h1 : ∏ i, M (σ⁻¹ i) i = ∏ i, M (σ i) i := by
        rw [← Equiv.prod_comp σ (fun i ↦ M (σ⁻¹ i) i)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h2 : σ⁻¹ (σ i) = i := σ.symm_apply_apply i
        rw [h2]
        exact hM.apply _ _
      rw [h1]
      exact CharTwo.add_self_eq_zero _
    · intro σ hσ _
      exact (Finset.mem_filter.mp hσ).2
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [inv_inv]
      exact fun h ↦ hσ h.symm
    · intro σ _
      exact inv_inv σ
  rw [h0, add_zero]

/-- In characteristic two the determinant of a symmetric matrix with zero diagonal is the sum
of the weights `∏ i, M (σ i) i` over the fixed-point-free involutions `σ`. -/
theorem evenDet_det_eq_sum_fpf (M : Matrix n n R) (hM : M.IsSymm) (h0 : ∀ i, M i i = 0) :
    M.det = ∑ σ ∈ univ.filter (fun σ : Equiv.Perm n ↦ σ⁻¹ = σ ∧ ∀ i, σ i ≠ i),
      ∏ i, M (σ i) i := by
  rw [evenDet_det_eq_sum_invol M hM]
  symm
  apply Finset.sum_subset
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact hσ.1
  · intro σ hσ hσ'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ hσ'
    have hex : ∃ i, σ i = i := by
      by_contra hc
      push Not at hc
      exact hσ' ⟨hσ, hc⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; exact h0 i)

end Ising3D
