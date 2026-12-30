module

public import AbcConjecture.Foundations.HarderNarasimhan.Forms

@[expose] public section

open Polynomial Matrix
open scoped BigOperators
noncomputable section
namespace AbcFoundations.HarderNarasimhan.HermiteInterpolation
variable {A : Type} [CommRing A]

def cf (e : ℕ) (f : A[X]) : Fin e → A := fun i => f.coeff i

theorem sum_coeff_mul_X_pow {f : A[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ i : Fin e, C (f.coeff i) * X ^ (i : ℕ) = f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i)]
  ext n
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem degree_mul_lt {q f : A[X]} {m e : ℕ} (hq : q.natDegree ≤ m) (hf : f.degree < e) :
    (q * f).degree < (e + m : ℕ) := by
  refine (degree_mul_le q f).trans_lt ?_
  rw [Nat.cast_add, add_comm (e : WithBot ℕ)]
  exact (add_le_add_left (degree_le_of_natDegree_le hq) _).trans_lt (WithBot.add_lt_add_left (by simp) hf)

theorem degree_X_pow_lt {e : ℕ} (i : Fin e) : (X ^ (i : ℕ) : A[X]).degree < e :=
  (degree_X_pow_le _).trans_lt (by exact_mod_cast i.2)

theorem mulBy_mulVec (q : A[X]) {f : A[X]} {e : ℕ} (hf : f.degree < e) (e' : ℕ) :
    mulBy q e e' *ᵥ cf e f = cf e' (q * f) := by
  funext r
  conv_rhs => rw [← sum_coeff_mul_X_pow hf]
  simp only [mulVec, dotProduct, mulBy, cf, Finset.mul_sum, finsetSum_coeff, mul_left_comm q, coeff_C_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem natDegree_rowLinearForm_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : (rowLinearForm g i).natDegree ≤ 1 := natDegree_linear_le

theorem natDegree_rowLinearForm_pow_le (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) : (rowLinearForm g i ^ n).natDegree ≤ n := by
  simpa using natDegree_pow_le_of_le n (natDegree_rowLinearForm_le g i)

theorem degree_col_lt (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (j : Fin e) :
    (rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j)).degree < e := by
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 (natDegree_mul_le.trans_lt ?_))
  have h₀ := natDegree_rowLinearForm_pow_le g 0 j
  have h₁ := natDegree_rowLinearForm_pow_le g 1 (e - 1 - j)
  omega

theorem exists_coeffColumn_eq {e : ℕ} (x : Fin e → A) : ∃ f : A[X], f.degree < e ∧ x = cf e f := by
  refine ⟨∑ i, C (x i) * X ^ (i : ℕ), ?_, funext fun i => ?_⟩
  · refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe e)).2 fun i _ => ?_)
    exact (degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 i.2)
  · simp [cf, Fin.val_inj]

theorem eq_of_coeffColumn_eq {e : ℕ} {f f' : A[X]} (hf : f.degree < e) (hf' : f'.degree < e)
    (h : cf e f = cf e f') : f = f' := by
  rw [← sum_coeff_mul_X_pow hf, ← sum_coeff_mul_X_pow hf']
  exact Finset.sum_congr rfl fun i _ => congrArg (C · * _) (congrFun h i)

def val (p : A × A) (d : ℕ) (f : A[X]) : A := MvPolynomial.eval ![p.1, p.2] (f.homogenize d)

theorem val_eq_sum (p : A × A) (d : ℕ) (f : A[X]) :
    val p d f = ∑ i : Fin (d + 1), p.1 ^ (i : ℕ) * p.2 ^ (d - i) * f.coeff i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => p.1 ^ i * p.2 ^ (d - i) * f.coeff i), val, homogenize, map_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, mul_comm]

theorem val_mul (p : A × A) {f f' : A[X]} {d d' : ℕ} (h : f.natDegree ≤ d) (h' : f'.natDegree ≤ d') :
    val p (d + d') (f * f') = val p d f * val p d' f' := by
  rw [val, homogenize_mul _ _ h h', map_mul, val, val]

theorem val_rowLinearForm (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    val p 1 (rowLinearForm g i) = g i 0 * p.1 + g i 1 * p.2 := by
  simp [val_eq_sum, rowLinearForm, coeff_X, coeff_C]
  ring

theorem val_rowLinearForm_pow (p : A × A) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) (n : ℕ) :
    val p n (rowLinearForm g i ^ n) = (g i 0 * p.1 + g i 1 * p.2) ^ n := by
  induction n with
  | zero => simp [val_eq_sum]
  | succ n ih => rw [pow_succ, val_mul p (natDegree_rowLinearForm_pow_le g i n) (natDegree_rowLinearForm_le g i), ih, val_rowLinearForm, pow_succ]

theorem map_rowLinearForm {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    (rowLinearForm g i).map φ = rowLinearForm (g.map φ) i := by
  simp [rowLinearForm]

theorem formMat_map {B : Type} [CommRing B] (φ : A →+* B) (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) :
    (formMat g e).map φ = formMat (g.map φ) e := by
  ext i j
  simp only [Matrix.map_apply, formMat, ← map_rowLinearForm, ← Polynomial.map_pow, ← Polynomial.map_mul, coeff_map]

theorem evRow_mul_formMat (γ : Matrix (Fin 2) (Fin 2) A) (p : A × A) (e : ℕ) : evRow p e * formMat γ e =
    evRow (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) e := by
  ext u j
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by have := j.2; omega⟩
  have h := val_mul p (natDegree_rowLinearForm_pow_le γ 0 j) (natDegree_rowLinearForm_pow_le γ 1 (d - j))
  rw [val_rowLinearForm_pow, val_rowLinearForm_pow, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 j.2), val_eq_sum] at h
  exact h

theorem formMat_mulVec (g : Matrix (Fin 2) (Fin 2) A) {e : ℕ} (y : Fin e → A) :
    formMat g e *ᵥ y = cf e (∑ j, C (y j) * (rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j))) := by
  funext i
  simp only [mulVec, dotProduct, formMat, cf, finsetSum_coeff, coeff_C_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem rowLinearForm_mul (g γ : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) :
    rowLinearForm (g * γ) i = C (g i 0) * rowLinearForm γ 0 + C (g i 1) * rowLinearForm γ 1 := by
  simp only [rowLinearForm, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  ring

theorem formMat_mul (g γ : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : formMat (g * γ) e = formMat γ e * formMat g e := by
  ext i j
  have h := congrFun₂ (evRow_mul_formMat (g.map C) (rowLinearForm γ 0, rowLinearForm γ 1) e) () j
  simp only [← formMat_map, evRow, Matrix.mul_apply, Matrix.map_apply, ← rowLinearForm_mul] at h
  rw [formMat, ← h, finsetSum_coeff, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun m _ => coeff_mul_C _ _ _

theorem formMat_one (e : ℕ) : formMat (1 : Matrix (Fin 2) (Fin 2) A) e = 1 := by
  ext i j
  simp [formMat, rowLinearForm, coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

theorem formMat_det {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (e : ℕ) :
    (formMat g e).det ≠ 0 := by
  have h := congrArg det (formMat_mul g g⁻¹ e)
  rw [Matrix.mul_nonsing_inv g hg.isUnit, formMat_one, det_one, det_mul] at h
  exact right_ne_zero_of_mul (h ▸ one_ne_zero)

end AbcFoundations.HarderNarasimhan.HermiteInterpolation
