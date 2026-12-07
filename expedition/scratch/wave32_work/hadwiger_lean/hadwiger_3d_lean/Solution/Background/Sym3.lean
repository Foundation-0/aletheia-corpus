import Solution.Background.SphericalBasic

open Set Metric Finset
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-!
# Symmetric `3 × 3` Matrices, Frobenius Inner Product, and Cross-Product Algebra

Linear-algebraic infrastructure for Section 3.3, Appendix A.2, and Appendix A.3 of `03/`:
- `Mat3`: `3 × 3` real matrices with Frobenius inner product.
- `Sym3`: the `6`-dimensional space `Sym₃(ℝ)` of real `3 × 3` symmetric matrices equipped
  with the Frobenius inner product `⟨A, B⟩_F = tr(A B)` and norm `‖A‖_F = √tr(A²)`.
- Trace-`1` `5`-dimensional hyperplane Carathéodory bound (`r ≤ 6`).
- `3`D cross product and Lagrange's identity `‖u × v‖₂² = ‖u‖₂² ‖v‖₂² - ⟨u, v⟩²`.
-/

/-- `3 × 3` real matrices equipped with the Frobenius Euclidean norm and inner product. -/
abbrev Mat3 := EuclideanSpace ℝ (Fin 3 × Fin 3)

/-- Convert `M : Mat3` to `Matrix (Fin 3) (Fin 3) ℝ`. -/
def toMat (M : Mat3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => M (i, j)

/-- Convert `Matrix (Fin 3) (Fin 3) ℝ` to `Mat3`. -/
def ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => M p.1 p.2)

/-- Identity matrix `I₃` in `Mat3`. -/
def matOne : Mat3 := ofMat 1

/-- Matrix determinant on `Mat3`. -/
def matDet (M : Mat3) : ℝ := (toMat M).det

/-- Matrix trace on `Mat3`. -/
def matTrace (M : Mat3) : ℝ := (toMat M).trace

/-- Action of `M : Mat3` on `R3` as a continuous linear map. -/
def matApply (M : Mat3) : R3 →L[ℝ] R3 :=
  (Matrix.toEuclideanLin (toMat M)).toContinuousLinearMap

/-- Rank-`1` outer-product matrix `v vᵀ` in `Mat3`. -/
def rankOne (v : R3) : Mat3 :=
  WithLp.toLp 2 (fun p : Fin 3 × Fin 3 => v p.1 * v p.2)

@[simp] lemma toMat_ofMat (M : Matrix (Fin 3) (Fin 3) ℝ) : toMat (ofMat M) = M := by
  ext i j; rfl

@[simp] lemma ofMat_toMat (M : Mat3) : ofMat (toMat M) = M := by
  ext ⟨i, j⟩; rfl

lemma toMat_zero : toMat 0 = 0 := by ext i j; rfl

lemma toMat_add (M N : Mat3) : toMat (M + N) = toMat M + toMat N := by ext i j; rfl

lemma toMat_sub (M N : Mat3) : toMat (M - N) = toMat M - toMat N := by ext i j; rfl

lemma toMat_smul (c : ℝ) (M : Mat3) : toMat (c • M) = c • toMat M := by ext i j; rfl

lemma toMat_matOne : toMat matOne = 1 := toMat_ofMat 1

lemma matApply_apply_coord (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = ∑ j : Fin 3, M (i, j) * x j := by
  simp [matApply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, toMat]

lemma matApply_zero (x : R3) : matApply 0 x = 0 := by
  ext i; simp [matApply_apply_coord]

lemma matApply_matOne (x : R3) : matApply matOne x = x := by
  ext i; rw [matApply_apply_coord]; simp [matOne, ofMat, Matrix.one_apply]

lemma matApply_add (M N : Mat3) (x : R3) :
    matApply (M + N) x = matApply M x + matApply N x := by
  ext i
  simp only [matApply_apply_coord, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matApply_smul (c : ℝ) (M : Mat3) (x : R3) :
    matApply (c • M) x = c • matApply M x := by
  ext i
  simp only [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matApply_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) (x : R3) :
    matApply (∑ a ∈ s, f a) x = ∑ a ∈ s, matApply (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matApply_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matApply_add, ih]

lemma matApply_rankOne (v x : R3) :
    matApply (rankOne v) x = inner ℝ v x • v := by
  ext i
  rw [matApply_apply_coord, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply]
  change ∑ j : Fin 3, (v i * v j) * x j = (∑ j : Fin 3, x j * v j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma rankOne_neg (v : R3) : rankOne (-v) = rankOne v := by
  ext ⟨i, j⟩
  change (-v i) * (-v j) = v i * v j
  ring

lemma rankOne_eq_iff {u v : R3} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    rankOne u = rankOne v ↔ u = v ∨ u = -v := by
  constructor
  · intro h
    have hinner_sq : (inner ℝ u v) ^ 2 = 1 := by
      have hcoord : ∀ i j : Fin 3, u i * u j = v i * v j := fun i j =>
        congr_arg (fun M : Mat3 => M (i, j)) h
      have hu2 : ∑ i : Fin 3, (u i) ^ 2 = 1 := by
        have := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 => ℝ) u
        rw [hu, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      have hv2 : ∑ j : Fin 3, (v j) ^ 2 = 1 := by
        have := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 3 => ℝ) v
        rw [hv, one_pow] at this
        simpa [Real.norm_eq_abs, sq_abs] using this.symm
      rw [PiLp.inner_apply]
      calc (∑ i : Fin 3, v i * u i) ^ 2
          = ∑ i : Fin 3, ∑ j : Fin 3, (v i * u i) * (v j * u j) := by
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        _ = ∑ i : Fin 3, ∑ j : Fin 3, (u i * u j) * (v i * v j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin 3, ∑ j : Fin 3, (v i) ^ 2 * (v j) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hcoord i j]; ring
        _ = (∑ i : Fin 3, (v i) ^ 2) * (∑ j : Fin 3, (v j) ^ 2) := by
              rw [Finset.sum_mul]
              exact (Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _).symm
        _ = 1 := by rw [hv2, mul_one]
    have habs : inner ℝ u v = 1 ∨ inner ℝ u v = -1 := sq_eq_one_iff.mp hinner_sq
    rcases habs with hp | hm
    · left
      have hsq : ‖u - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hv, hp]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    · right
      have hsq : ‖u + v‖ ^ 2 = 0 := by rw [norm_add_sq_real, hu, hv, hm]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro (rfl | rfl)
    · rfl
    · exact rankOne_neg v

lemma matApply_mul (M N : Mat3) (x : R3) :
    matApply (ofMat (toMat M * toMat N)) x = matApply M (matApply N x) := by
  ext i
  simp only [matApply_apply_coord, ofMat, toMat, Matrix.mul_apply, Matrix.of_apply]
  change ∑ j : Fin 3, (∑ k : Fin 3, M (i, k) * N (k, j)) * x j =
    ∑ k : Fin 3, M (i, k) * ∑ j : Fin 3, N (k, j) * x j
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

lemma matDet_matOne : matDet matOne = 1 := by simp [matDet, toMat_matOne]

lemma matDet_smul (c : ℝ) (M : Mat3) : matDet (c • M) = c ^ 3 * matDet M := by
  simp [matDet, toMat_smul, Fintype.card_fin]

lemma matDet_mul (M N : Mat3) :
    matDet (ofMat (toMat M * toMat N)) = matDet M * matDet N := by
  simp [matDet, Matrix.det_mul]

lemma continuous_matDet : Continuous matDet := by
  have heq : matDet = fun M =>
      toMat M 0 0 * toMat M 1 1 * toMat M 2 2 -
      toMat M 0 0 * toMat M 1 2 * toMat M 2 1 -
      toMat M 0 1 * toMat M 1 0 * toMat M 2 2 +
      toMat M 0 1 * toMat M 1 2 * toMat M 2 0 +
      toMat M 0 2 * toMat M 1 0 * toMat M 2 1 -
      toMat M 0 2 * toMat M 1 1 * toMat M 2 0 := by
    funext M; exact Matrix.det_fin_three (toMat M)
  rw [heq]
  have hcoord : ∀ i j : Fin 3, Continuous (fun M : Mat3 => toMat M i j) := fun i j =>
    (EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous
  fun_prop

lemma continuous_matApply_fst (x : R3) : Continuous (fun M : Mat3 => matApply M x) := by
  have hpi : Continuous (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) :=
    continuous_pi fun i => continuous_finsetSum _ fun j _ =>
      ((EuclideanSpace.proj (i, j) : Mat3 →L[ℝ] ℝ).continuous).mul continuous_const
  have heq : (fun M : Mat3 => matApply M x) =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
        (fun M : Mat3 => fun i : Fin 3 => ∑ j : Fin 3, M (i, j) * x j) := by
    funext M; ext i; exact matApply_apply_coord M x i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

lemma continuous_rankOne : Continuous rankOne := by
  have hpi : Continuous (fun v : R3 => fun p : Fin 3 × Fin 3 => v p.1 * v p.2) :=
    continuous_pi fun p =>
      ((EuclideanSpace.proj p.1 : R3 →L[ℝ] ℝ).continuous).mul
        ((EuclideanSpace.proj p.2 : R3 →L[ℝ] ℝ).continuous)
  exact (EuclideanSpace.equiv (Fin 3 × Fin 3) ℝ).symm.continuous.comp hpi

lemma inner_mat3_eq (A B : Mat3) :
    inner ℝ A B = ∑ i : Fin 3, ∑ j : Fin 3, A (i, j) * B (i, j) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [mul_comm]

lemma norm_mat3_sq (A : Mat3) :
    ‖A‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (A (i, j)) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_mat3_eq]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (sq (A (i, j))).symm

/-- Operator-to-Frobenius bound `‖M x‖₂ ≤ ‖M‖_F ‖x‖₂`. -/
lemma norm_matApply_le_frob (M : Mat3) (x : R3) :
    ‖matApply M x‖ ≤ ‖M‖ * ‖x‖ := by
  have hsq : ‖matApply M x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    have hx_sq : ‖x‖ ^ 2 = ∑ j : Fin 3, (x j) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun j _ => by simp [Real.norm_eq_abs, sq_abs]
    have hy_sq : ‖matApply M x‖ ^ 2 = ∑ i : Fin 3, ((matApply M x) i) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [hy_sq, mul_pow, norm_mat3_sq, hx_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [matApply_apply_coord]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M (i, j)) (fun j => x j)
  nlinarith [norm_nonneg (matApply M x), mul_nonneg (norm_nonneg M) (norm_nonneg x)]

lemma inner_mat3_matOne (A : Mat3) : inner ℝ A matOne = matTrace A := by
  rw [inner_mat3_eq]
  unfold matTrace Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun i _ => by simp [matOne, ofMat, toMat, Matrix.one_apply]

lemma inner_mat3_rankOne (A : Mat3) (v : R3) :
    inner ℝ A (rankOne v) = inner ℝ v (matApply A v) := by
  rw [inner_mat3_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matApply_apply_coord]
  change ∑ j : Fin 3, A (i, j) * (v i * v j) = (∑ j : Fin 3, A (i, j) * v j) * v i
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma matTrace_zero : matTrace 0 = 0 := by
  unfold matTrace; rw [toMat_zero, Matrix.trace_zero]

lemma matTrace_matOne : matTrace matOne = 3 := by
  unfold matTrace Matrix.trace Matrix.diag; simp [toMat_matOne]

lemma matTrace_add (A B : Mat3) : matTrace (A + B) = matTrace A + matTrace B := by
  unfold matTrace; rw [toMat_add, Matrix.trace_add]

lemma matTrace_sub (A B : Mat3) : matTrace (A - B) = matTrace A - matTrace B := by
  unfold matTrace; rw [toMat_sub, Matrix.trace_sub]

lemma matTrace_smul (c : ℝ) (A : Mat3) : matTrace (c • A) = c * matTrace A := by
  unfold matTrace; rw [toMat_smul, Matrix.trace_smul, smul_eq_mul]

lemma matTrace_sum {ι : Type*} (s : Finset ι) (f : ι → Mat3) :
    matTrace (∑ a ∈ s, f a) = ∑ a ∈ s, matTrace (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matTrace_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, matTrace_add, ih]

lemma matTrace_rankOne (v : R3) : matTrace (rankOne v) = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  unfold matTrace Matrix.trace Matrix.diag
  exact Finset.sum_congr rfl fun i _ => by simp [rankOne, toMat, sq]

lemma matDet_one_add_smul_expansion (A : Mat3) :
    ∃ c₂ c₃ : ℝ, ∀ ε : ℝ,
      matDet (matOne + ε • A) = 1 + ε * matTrace A + ε ^ 2 * c₂ + ε ^ 3 * c₃ := by
  let a := toMat A
  refine ⟨a 0 0 * a 1 1 + a 0 0 * a 2 2 + a 1 1 * a 2 2 -
            a 0 1 * a 1 0 - a 0 2 * a 2 0 - a 1 2 * a 2 1,
          a 0 0 * a 1 1 * a 2 2 - a 0 0 * a 1 2 * a 2 1 -
            a 0 1 * a 1 0 * a 2 2 + a 0 1 * a 1 2 * a 2 0 +
            a 0 2 * a 1 0 * a 2 1 - a 0 2 * a 1 1 * a 2 0, fun ε => ?_⟩
  unfold matDet matTrace Matrix.trace Matrix.diag
  rw [Matrix.det_fin_three, toMat_add, toMat_matOne, toMat_smul, Fin.sum_univ_three]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, a]
  simp only [Fin.reduceEq, ↓reduceIte]
  ring

/-- Invertible `Mat3` yields a continuous linear equivalence `R3 ≃L[ℝ] R3`. -/
def matEquiv (M : Mat3) (hdet : matDet M ≠ 0) : R3 ≃L[ℝ] R3 :=
  let hunit : IsUnit (toMat M).det := isUnit_iff_ne_zero.mpr hdet
  let e : R3 ≃ₗ[ℝ] R3 :=
    { toFun := matApply M
      map_add' := map_add (matApply M)
      map_smul' := map_smul (matApply M)
      invFun := matApply (ofMat (toMat M)⁻¹)
      left_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.nonsing_inv_mul _ hunit, ← matOne, matApply_matOne]
      right_inv := fun x => by
        rw [← matApply_mul, toMat_ofMat, Matrix.mul_nonsing_inv _ hunit, ← matOne, matApply_matOne] }
  e.toContinuousLinearEquiv

@[simp] lemma matEquiv_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    matEquiv M hdet x = matApply M x := rfl

@[simp] lemma matEquiv_symm_apply (M : Mat3) (hdet : matDet M ≠ 0) (x : R3) :
    (matEquiv M hdet).symm x = matApply (ofMat (toMat M)⁻¹) x := rfl

/-! ### `Sym₃(ℝ)` with Frobenius Inner Product `⟨A, B⟩_F = tr(A B)` -/

/-- The `6`-dimensional real subspace `Sym₃(ℝ) ⊂ Mat3` of symmetric `3 × 3` matrices. -/
def Sym3Sub : Submodule ℝ Mat3 where
  carrier := {M : Mat3 | ∀ i j : Fin 3, M (i, j) = M (j, i)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {A B} hA hB i j => by
    change A (i, j) + B (i, j) = A (j, i) + B (j, i)
    rw [hA i j, hB i j]
  smul_mem' := fun c {A} hA i j => by
    change c * A (i, j) = c * A (j, i)
    rw [hA i j]

/-- The real inner-product space `Sym₃(ℝ)` of symmetric `3 × 3` matrices. -/
abbrev Sym3 := ↥Sym3Sub

/-- Identity matrix `I₃ ∈ Sym₃(ℝ)`. -/
def symOne : Sym3 :=
  ⟨matOne, fun i j => by
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) j i
    simp [Matrix.one_apply, eq_comm]⟩

/-- Symmetric outer product `v vᵀ ∈ Sym₃(ℝ)`. -/
def symRankOne (v : R3) : Sym3 :=
  ⟨rankOne v, fun i j => by
    change v i * v j = v j * v i
    ring⟩

lemma continuous_symRankOne : Continuous symRankOne :=
  continuous_rankOne.subtype_mk _

/-- Matrix trace as a linear functional on `Sym₃(ℝ)`. -/
def symTraceLin : Sym3 →ₗ[ℝ] ℝ where
  toFun A := matTrace A.1
  map_add' A B := matTrace_add A.1 B.1
  map_smul' c A := by simp [matTrace_smul]

/-- For `A, B ∈ Sym₃(ℝ)`, the Frobenius inner product equals `tr(A B)`. -/
lemma inner_sym3_eq_trace_mul (A B : Sym3) :
    inner ℝ A B = (toMat A.1 * toMat B.1).trace := by
  change inner ℝ A.1 B.1 = (toMat A.1 * toMat B.1).trace
  rw [inner_mat3_eq]
  unfold Matrix.trace Matrix.diag
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change A.1 (i, j) * B.1 (i, j) = A.1 (i, j) * B.1 (j, i)
  rw [B.2 i j]

/-- For `A ∈ Sym₃(ℝ)`, the Frobenius norm equals `√tr(A²)`. -/
lemma norm_sym3_eq_sqrt_trace_sq (A : Sym3) :
    ‖A‖ = Real.sqrt ((toMat A.1 * toMat A.1).trace) := by
  rw [← Real.sqrt_sq (norm_nonneg A), ← real_inner_self_eq_norm_sq, inner_sym3_eq_trace_mul]

lemma inner_sym3_symOne (A : Sym3) : inner ℝ A symOne = symTraceLin A :=
  inner_mat3_matOne A.1

lemma inner_sym3_symRankOne (A : Sym3) (v : R3) :
    inner ℝ A (symRankOne v) = inner ℝ v (matApply A.1 v) :=
  inner_mat3_rankOne A.1 v

lemma symTrace_symOne : symTraceLin symOne = 3 := matTrace_matOne

lemma symTrace_symRankOne (v : R3) : symTraceLin (symRankOne v) = ‖v‖ ^ 2 :=
  matTrace_rankOne v

lemma norm_matApply_sym3_le (H : Sym3) {u : R3} (hu : ‖u‖ = 1) :
    ‖matApply H.1 u‖ ≤ ‖H‖ := by
  calc ‖matApply H.1 u‖ ≤ ‖H.1‖ * ‖u‖ := norm_matApply_le_frob H.1 u
    _ = ‖H‖ := by rw [hu, mul_one]; rfl

/-- Explicit `6`-coordinate linear equivalence `Sym₃(ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
def sym3EquivFin6 : Sym3 ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun A := ![A.1 (0, 0), A.1 (1, 1), A.1 (2, 2), A.1 (0, 1), A.1 (0, 2), A.1 (1, 2)]
  map_add' A B := by
    ext k; fin_cases k <;> rfl
  map_smul' c A := by
    ext k; fin_cases k <;> rfl
  invFun y :=
    ⟨ofMat ![![y 0, y 3, y 4], ![y 3, y 1, y 5], ![y 4, y 5, y 2]], by
      intro i j
      fin_cases i <;> fin_cases j <;> rfl⟩
  left_inv A := by
    apply Subtype.ext
    ext ⟨i, j⟩
    have hsym := A.2
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · rfl
    · exact (hsym 1 0).symm
    · rfl
    · rfl
    · exact (hsym 2 0).symm
    · exact (hsym 2 1).symm
    · rfl
  right_inv y := by
    ext k; fin_cases k <;> rfl

/-- `dim_ℝ Sym₃(ℝ) = 6`. -/
lemma finrank_sym3 : Module.finrank ℝ Sym3 = 6 := by
  rw [LinearEquiv.finrank_eq sym3EquivFin6, Module.finrank_fin_fun]

/-- The trace-`0` subspace `{X ∈ Sym₃(ℝ) | tr(X) = 0}` has dimension `5`. -/
lemma finrank_ker_symTraceLin : Module.finrank ℝ (LinearMap.ker symTraceLin) = 5 := by
  have hrel := LinearMap.finrank_range_add_finrank_ker symTraceLin
  have hrange : LinearMap.range symTraceLin = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨(r / 3) • symOne, ?_⟩
    rw [map_smul, symTrace_symOne, smul_eq_mul]
    ring
  rw [hrange, finrank_top, Module.finrank_self, finrank_sym3] at hrel
  omega

/-- Compactness of the convex hull of a compact subset of `Sym₃(ℝ)`. -/
lemma isCompact_convexHull_sym3 {s : Set Sym3} (hs : IsCompact s) :
    IsCompact (convexHull ℝ s) := by
  by_cases hne : s.Nonempty
  · rcases hne with ⟨x₀, hx₀⟩
    let d := Module.finrank ℝ Sym3
    let K : Set ((Fin (d + 1) → ℝ) × (Fin (d + 1) → Sym3)) :=
      stdSimplex ℝ (Fin (d + 1)) ×ˢ Set.pi Set.univ (fun _ => s)
    let Φ : (Fin (d + 1) → ℝ) × (Fin (d + 1) → Sym3) → Sym3 :=
      fun p => ∑ i : Fin (d + 1), p.1 i • p.2 i
    have hK_comp : IsCompact K :=
      IsCompact.prod (isCompact_stdSimplex ℝ (Fin (d + 1))) (isCompact_univ_pi fun _ => hs)
    have hΦ_cont : Continuous Φ :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ s = Φ '' K := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hz, hind, hwpos, hwsum, hcomb⟩ :=
          eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ d + 1 :=
          (AffineIndependent.card_le_finrank_succ hind).trans
            (Nat.add_le_add_right (Submodule.finrank_le _) 1)
        let e := Fintype.equivFin ι
        let w' : Fin (d + 1) → ℝ := fun k =>
          if hk : k.1 < Fintype.card ι then w (e.symm ⟨k.1, hk⟩) else 0
        let z' : Fin (d + 1) → Sym3 := fun k =>
          if hk : k.1 < Fintype.card ι then z (e.symm ⟨k.1, hk⟩) else x₀
        refine ⟨(w', z'), ⟨?_, ?_⟩, ?_⟩
        · refine ⟨fun k => ?_, ?_⟩
          · dsimp only [w']; split_ifs with hk
            · exact le_of_lt (hwpos _)
            · exact le_refl 0
          · have hsum_eq : ∑ k : Fin (d + 1), w' k = ∑ j : Fin (Fintype.card ι), w (e.symm j) := by
              rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
                (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
              have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι),
                  w' k = 0 := by
                refine Finset.sum_eq_zero fun k hk => ?_
                have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', hnk]
              rw [hzero, add_zero]
              refine Finset.sum_bij
                (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
                (fun _ _ => Finset.mem_univ _)
                (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
                (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
                (fun k hk => by
                  have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                  simp [w', hk'])
            rw [hsum_eq, Equiv.sum_comp e.symm w, hwsum]
        · intro k _
          dsimp only [z']; split_ifs with hk
          · exact hz (Set.mem_range_self _)
          · exact hx₀
        · dsimp only [Φ]
          have hsum_eq : ∑ k : Fin (d + 1), w' k • z' k =
              ∑ j : Fin (Fintype.card ι), w (e.symm j) • z (e.symm j) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
              (p := fun k : Fin (d + 1) => k.1 < Fintype.card ι)]
            have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin (d + 1) => ¬ k.1 < Fintype.card ι),
                w' k • z' k = 0 := by
              refine Finset.sum_eq_zero fun k hk => ?_
              have hnk : ¬ k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
              simp [w', hnk]
            rw [hzero, add_zero]
            refine Finset.sum_bij
              (fun k hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (Fintype.card ι)))
              (fun _ _ => Finset.mem_univ _)
              (fun k₁ _ k₂ _ h => Fin.ext (congr_arg (Fin.val : Fin (Fintype.card ι) → ℕ) h))
              (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
              (fun k hk => by
                have hk' : k.1 < Fintype.card ι := (Finset.mem_filter.mp hk).2
                simp [w', z', hk'])
          rw [hsum_eq, Equiv.sum_comp e.symm (fun i => w i • z i), hcomb]
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
          (fun i _ => subset_convexHull ℝ s (hz i (mem_univ i)))
    rw [hEq]
    exact hK_comp.image hΦ_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

/-- Carathéodory's theorem in the `5`-dimensional trace-`1` affine hyperplane of `Sym₃(ℝ)`:
every point in `convexHull ℝ s` (where `tr(X) = 1` on `s`) is a positive convex combination
of `r ≤ 6` pairwise distinct elements of `s`. -/
lemma caratheodory_sym3_trace_one {s : Set Sym3} (htr : ∀ X ∈ s, symTraceLin X = 1)
    {Y : Sym3} (hY : Y ∈ convexHull ℝ s) :
    ∃ (r : ℕ) (z : Fin r → Sym3) (α : Fin r → ℝ),
      r ≤ 6 ∧
      Function.Injective z ∧
      (∀ i : Fin r, z i ∈ s) ∧
      (∀ i : Fin r, 0 < α i) ∧
      (∑ i : Fin r, α i = 1) ∧
      (∑ i : Fin r, α i • z i = Y) := by
  obtain ⟨ι, hfin, z₀, α₀, hz₀_range, hz₀_ind, hα₀_pos, hα₀_sum, hcomb⟩ :=
    eq_pos_convex_span_of_mem_convexHull hY
  have hvspan : vectorSpan ℝ (Set.range z₀) ≤ LinearMap.ker symTraceLin := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, ⟨i, rfl⟩, y, ⟨j, rfl⟩, rfl⟩
    change symTraceLin (z₀ i - z₀ j) = 0
    rw [map_sub, htr _ (hz₀_range ⟨i, rfl⟩), htr _ (hz₀_range ⟨j, rfl⟩), sub_self]
  have hcard : Fintype.card ι ≤ 6 := by
    calc Fintype.card ι
        ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range z₀)) + 1 :=
          AffineIndependent.card_le_finrank_succ hz₀_ind
      _ ≤ Module.finrank ℝ (LinearMap.ker symTraceLin) + 1 :=
          Nat.add_le_add_right (Submodule.finrank_mono hvspan) 1
      _ = 6 := by rw [finrank_ker_symTraceLin]
  let r : ℕ := Fintype.card ι
  let e : Fin r ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨r, fun i => z₀ (e i), fun i => α₀ (e i), hcard, hz₀_ind.injective.comp e.injective,
    fun i => hz₀_range ⟨e i, rfl⟩,
    fun i => hα₀_pos (e i),
    by rw [Equiv.sum_comp e α₀, hα₀_sum],
    by rw [Equiv.sum_comp e (fun i => α₀ i • z₀ i), hcomb]⟩

/-! ### `3`D Cross Product and Lagrange's Identity (for Appendix A.3) -/

/-- `3`D Euclidean cross product `u × v` in `R3`. -/
def cross3 (u v : R3) : R3 :=
  WithLp.toLp 2 ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[simp] lemma cross3_zero (u v : R3) : cross3 u v 0 = u 1 * v 2 - u 2 * v 1 := rfl
@[simp] lemma cross3_one (u v : R3) : cross3 u v 1 = u 2 * v 0 - u 0 * v 2 := rfl
@[simp] lemma cross3_two (u v : R3) : cross3 u v 2 = u 0 * v 1 - u 1 * v 0 := rfl

/-- Lagrange's cross-product identity: `‖u × v‖₂² = ‖u‖₂² ‖v‖₂² - ⟨u, v⟩²`. -/
lemma norm_cross3_sq (u v : R3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - (inner ℝ u v) ^ 2 := by
  have hnorm : ∀ w : R3, ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 := fun w => by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [hnorm, hnorm, hnorm, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

/-- `i`-th row of `T : Matrix (Fin 3) (Fin 3) ℝ` as a vector in `R3`. -/
def rowVec (T : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => T i j)

@[simp] lemma rowVec_apply (T : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    rowVec T i j = T i j := rfl

lemma matApply_coord_eq_inner_rowVec (M : Mat3) (x : R3) (i : Fin 3) :
    (matApply M x) i = inner ℝ (rowVec (toMat M) i) x := by
  rw [matApply_apply_coord, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ => by simp [toMat, mul_comm]

/-- Scalar triple product formulas for `det T` in all cyclic row orderings. -/
lemma det_eq_inner_row0_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 0) (cross3 (rowVec T 1) (rowVec T 2)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

lemma det_eq_inner_row1_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 1) (cross3 (rowVec T 2) (rowVec T 0)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

lemma det_eq_inner_row2_cross (T : Matrix (Fin 3) (Fin 3) ℝ) :
    T.det = inner ℝ (rowVec T 2) (cross3 (rowVec T 0) (rowVec T 1)) := by
  rw [Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [rowVec_apply, cross3_zero, cross3_one, cross3_two, RCLike.inner_apply, conj_trivial]
  ring

end

end Hadwiger3D
