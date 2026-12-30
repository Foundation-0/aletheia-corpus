import Door29.Extract
import Door29.Ortho

/-!
# Dual Gram matrix of independent first forms

For a row basis A and diagonal sign matrix Q, the primal vectors dual
under the quadratic pairing to the selected forms are Q Aᵀ eᵢ. Thus the
dual Gram matrix is A Q Aᵀ. Every projection and frame obtained in these
coordinates is transported back to the original tensor coordinates.
-/

namespace Door25.Lower
open Lean.Grind Semiring CommSemiring Ring
open Door25.LA Door25.Pivot

variable {K : Type} [Field K] {n d : Nat}

def diagSigns (σ : Fin n → K) : Mat K n n := fun i j => σ i * ident i j

def dualMap (σ : Fin n → K) (A : Mat K n n) := mm (diagSigns σ) (transpose A)

def dualGram (σ : Fin n → K) (A : Mat K n n) := mm A (dualMap σ A)

theorem signs_symmetric (σ : Fin n → K) : transpose (diagSigns σ) = diagSigns σ := by
  funext i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [transpose, diagSigns, ident, h, Ne.symm h, ite_false, mul_zero]

theorem dual_symm (σ : Fin n → K) (A : Mat K n n) (i j : Fin n) :
    dualGram σ A i j = dualGram σ A j i := by
  have e : transpose (dualGram σ A) = dualGram σ A := by
    rw [dualGram, dualMap, transpose_mm, transpose_mm, signs_symmetric,
      transpose_transpose, mm_assoc]
  exact congrFun (congrFun e j) i

theorem signs_mv (σ : Fin n → K) (x : V K n) (i : Fin n) :
    mv (diagSigns σ) x i = σ i * x i := by
  simp only [mv, diagSigns, mul_assoc, fsum_mul_left, fsum_ident]

theorem signs_involutive {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1) :
    mm (diagSigns σ) (diagSigns σ) = ident := by
  funext i j
  change mv (diagSigns σ) (fun k => σ k * ident k j) i = ident i j
  rw [signs_mv, ← mul_assoc, sgn, one_mul]

theorem mm_independent {A B : Mat K n n} (ha : Independent A) (hb : Independent B) :
    Independent (mm A B) := by
  intro x h
  rw [mv_mm] at h
  exact hb x (ha _ h)

theorem dual_independent {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    {A : Mat K n n} (ha : Independent A) : Independent (dualGram σ A) := by
  obtain ⟨B, ba⟩ := ha.left_inverse
  have ab := saturated_inverse ba
  have ht : mm (transpose B) (transpose A) = ident := by
    rw [← transpose_mm, ab, transpose_ident]
  exact mm_independent ha (mm_independent (independent_of_left_inverse (signs_involutive sgn))
    (independent_of_left_inverse ht))

theorem move_transpose (A : Mat K n n) (x y : V K n) :
    fsum (fun i => mv (transpose A) x i * y i) = fsum (fun i => x i * mv A y i) := by
  simp only [mv, transpose, ← fsum_mul_right, ← fsum_mul_left]
  rw [fsum_comm (fun i j => A j i * x j * y i)]
  apply congrArg fsum
  funext i
  apply congrArg fsum
  funext j
  rw [mul_comm (A i j), mul_assoc]

theorem dual_pair {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    (A : Mat K n n) (x y : V K n) :
    fsum (fun i => mv (dualMap σ A) y i * (σ i * mv (dualMap σ A) x i)) =
      gram (dualGram σ A) x y := by
  rw [dualGram, gram, mv_mm A, ← move_transpose]
  apply congrArg fsum
  funext i
  unfold dualMap
  rw [mv_mm, signs_mv, mul_comm (σ i) (mv (transpose A) y i), mul_assoc,
    ← mul_assoc (σ i), sgn, one_mul]

variable [IsCharP K 0]

theorem dual_frame {σ : Fin n → K} (sgn : ∀ i, σ i * σ i = 1)
    {A : Mat K n n} (ha : Independent A) {s : List (Fin n)}
    (sq : ∀ z : K, ∃ t, t*t = z) (p : Projects (gram (dualGram σ A)) s)
    (hd : s.length + d ≤ n) :
    ∃ w : Fin d → V K n, (∀ i, ∀ j ∈ s, mv A (w i) j = 0) ∧
      ∀ i j, fsum (fun k => w j k * (σ k * w i k)) = ident i j := by
  have reg := gram_regular _ (dual_symm σ A) (dual_independent sgn ha)
  obtain ⟨u, hu, he⟩ := orthonormal sq reg p hd
  refine ⟨fun i => mv (dualMap σ A) (u i), ?_, ?_⟩
  · intro i j hj
    have eq := hu i j hj
    rw [gram_axis, dualGram, mv_mm A] at eq
    exact eq
  · intro i j
    exact (dual_pair sgn A (u i) (u j)).trans (he i j)

end Door25.Lower
