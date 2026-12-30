module

public import AbcConjecture.Foundations.HarderNarasimhan.Forms
import AbcConjecture.Foundations.HarderNarasimhan.HermiteInterpolation.CoefficientColumns

@[expose] public section

open Polynomial
open scoped BigOperators Kronecker
noncomputable section
namespace AbcFoundations
namespace HarderNarasimhan
namespace SectionProducts
variable {A : Type} [CommRing A] {μ ι κ : Type}

def mult (A : Type) [CommRing A] (e e' n : ℕ) : Matrix (Fin n) (Fin e × Fin e') A := fun r q =>
  if (r : ℕ) = q.1 + q.2 then 1 else 0

theorem mul_mult_apply {e e' n : ℕ} (t : Matrix μ (Fin n) A) (m : μ) (i : Fin e) (j : Fin e')
    (h : (i : ℕ) + j < n) : (t * mult A e e' n) m (i, j) = t m ⟨i + j, h⟩ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single ⟨i + j, h⟩ (fun r _ hr => ?_) (by simp)]
  · simp [mult]
  · rw [mult, ite_eq_right fun h' => hr (Fin.ext h'), mul_zero]

theorem mult_mul_kron_apply {e e' n : ℕ} (t : Matrix (Fin e) ι A) (t' : Matrix (Fin e') κ A) (r : Fin n) (i : ι)
    (j : κ) {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e') (ht : ∀ a, t a i = f.coeff a)
    (ht' : ∀ b, t' b j = f'.coeff b) : (mult A e e' n * t ⊗ₖ t') r (i, j) = (f * f').coeff r := by
  conv_rhs => rw [← HermiteInterpolation.sum_coeff_mul_X_pow hf, ← HermiteInterpolation.sum_coeff_mul_X_pow hf', Finset.sum_mul_sum]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, finsetSum_coeff, Matrix.kroneckerMap_apply, ht, ht']
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_mul_mul_comm, ← C_mul, ← pow_add, coeff_C_mul_X_pow, mult]
  simp

theorem mult_mul_mulBy {q q' : A[X]} {d d' e e' : ℕ} (hq : q.natDegree + d < e) (hq' : q'.natDegree + d' < e')
    (n : ℕ) : mult A e e' n * mulBy q (d + 1) e ⊗ₖ mulBy q' (d' + 1) e' =
      mulBy (q * q') (d + d' + 1) n * mult A (d + 1) (d' + 1) (d + d' + 1) := by
  have deg {q : A[X]} {d e : ℕ} (hq : q.natDegree + d < e) (i : Fin (d + 1)) :
      degree (q * X ^ (i : ℕ)) < (e : WithBot ℕ) :=
    (HermiteInterpolation.degree_mul_lt (q := q) le_rfl (HermiteInterpolation.degree_X_pow_lt i)).trans_le (Nat.cast_le.2 (by omega))
  ext r ⟨i, j⟩
  rw [mult_mul_kron_apply _ _ r i j (deg hq i) (deg hq' j) (fun _ => rfl) fun _ => rfl,
    mul_mult_apply _ _ i j (by omega), mulBy, mul_mul_mul_comm, pow_add]

theorem mult_mul_formMat (g : Matrix (Fin 2) (Fin 2) A) (d d' : ℕ) :
    mult A (d + 1) (d' + 1) (d + d' + 1) * formMat g (d + 1) ⊗ₖ formMat g (d' + 1) =
      formMat g (d + d' + 1) * mult A (d + 1) (d' + 1) (d + d' + 1) := by
  ext r ⟨i, j⟩
  rw [mult_mul_kron_apply _ _ r i j (HermiteInterpolation.degree_col_lt g i) (HermiteInterpolation.degree_col_lt g j) (fun _ => rfl) fun _ => rfl,
    mul_mult_apply _ _ i j (by omega), formMat, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]

theorem evRow_mul_mult (p : A × A) (d d' : ℕ) :
    evRow p (d + d' + 1) * mult A (d + 1) (d' + 1) (d + d' + 1) =
      sel A (fun _ : Unit => ((), ())) * evRow p (d + 1) ⊗ₖ evRow p (d' + 1) := by
  ext u ⟨i, j⟩
  rw [mul_mult_apply _ _ i j (by omega), Matrix.mul_apply, Fintype.sum_subsingleton _ ((), ()),
    Matrix.kroneckerMap_apply, evRow, evRow, evRow, mul_mul_mul_comm, ← pow_add, ← pow_add,
    show d + 1 - 1 - i + (d' + 1 - 1 - j) = d + d' + 1 - 1 - (i + j) by omega]
  simp [sel]

end SectionProducts
end HarderNarasimhan
end AbcFoundations
