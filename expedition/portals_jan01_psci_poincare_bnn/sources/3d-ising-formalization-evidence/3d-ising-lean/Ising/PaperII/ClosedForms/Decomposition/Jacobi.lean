import Ising.Shared.Foundations.Prelude

/-!
# Stage NoGoD: Jacobi's formula for the derivative of a determinant

For a derivation `D` of a commutative ring `A` and a square matrix `M` over `A`,

`D (det M) = Tr(adj(M) · D M)`,

where `D M` is the matrix of the derivatives of the entries (`noGoD_jacobi`).

* `noGoD_leibniz_prod`: the Leibniz rule for a finite product,
  `D (∏_{i ∈ s} f_i) = ∑_{i ∈ s} (∏_{j ∈ s, j ≠ i} f_j) · D f_i`.
* `noGoD_derivation_det`: `D (det M) = ∑_j det M^{(j)}`, where `M^{(j)}` is `M` with its column
  `j` replaced by the derivatives of its entries (Leibniz on the sum over permutations).
* `noGoD_jacobi`: Cramer's rule turns `det M^{(j)}` into the `j`-th diagonal entry of
  `adj(M) · D M`.

The statement is generic; stage NoGoD applies it to the `18 × 18` symbol of the decorated cubic
lattice and the Euler derivation `z ∂/∂z`.
-/

set_option autoImplicit false

namespace Ising3D

/-- **Leibniz rule for finite products**:
`D (∏_{i ∈ s} f_i) = ∑_{i ∈ s} (∏_{j ∈ s, j ≠ i} f_j) · D f_i`. -/
theorem noGoD_leibniz_prod {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [DecidableEq ι] (D : Derivation R A A) (s : Finset ι) (f : ι → A) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h)), mul_assoc]

/-- A derivation commutes with the sign of a permutation. -/
theorem noGoD_derivation_sign_mul {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (σ : Equiv.Perm ι) (x : A) :
    D (((Equiv.Perm.sign σ : ℤ) : A) * x) = ((Equiv.Perm.sign σ : ℤ) : A) * D x := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- **The derivative of a determinant, column by column**: `D (det M) = ∑_j det M^{(j)}`, where
`M^{(j)}` is `M` with its column `j` replaced by the derivatives `D M_{ij}` of its entries. -/
theorem noGoD_derivation_det {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Fintype ι] [DecidableEq ι] (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = ∑ j, (M.updateCol j fun i ↦ D (M i j)).det := by
  simp only [Matrix.det_apply', map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [noGoD_derivation_sign_mul, noGoD_leibniz_prod, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Matrix.updateCol_self,
    mul_comm (D (M (σ j) j))]
  congr 2
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)]

/-- Jacobi's formula for a derivation: `D(det M) = Tr(adj(M) · D M)`. -/
theorem noGoD_jacobi {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype ι]
    [DecidableEq ι] (D : Derivation R A A) (M : Matrix ι ι A) :
    D M.det = Matrix.trace (M.adjugate * M.map D) := by
  rw [noGoD_derivation_det, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.diag_apply,
    Matrix.mul_apply]
  rfl

end Ising3D
