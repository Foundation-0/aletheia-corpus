import Ising.PaperII.Results.Definitions.FitFamilies
import Ising.PaperII.Numerics.Estimates.Heat

set_option autoImplicit false

/-!
# Paper II, C76: generic theory for the specific-heat range

The certificate of one fit of the specific-heat family:
* weighted least squares by Gram determinants: `det G ≤ det P · rss(A)` for every amplitude
  vector, with equality at the least-squares amplitudes when `det P ≠ 0`, where `P` is the Gram
  matrix of the columns and `G` that of the columns and the data;
* the profile of a fit, with the columns divided by `α - δ + 1` (the rescaled columns span at least
  the same space), is bounded below by `det G / (Φ det P)`, with equality where no factor vanishes;
* integer polynomials in `t = 20 α` for `det G` and `det P` (the determinant by Laplace expansion
  of lists, equal to `Matrix.det`), and positivity on cells by a Taylor shift.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries
open Matrix

noncomputable section

namespace IsingGalois

/-! ### Weighted Gram matrices and least squares -/

/-- The weighted Gram matrix `Σ_j ω_j v_a(j) v_b(j)` of a family of vectors. -/
def chRH_aux_gram {n : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin n → ℕ → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∑ j ∈ js, ω j * v a j * v b j

/-- The weighted residual sum of squares of the last vector against the first `m`. -/
def chRH_aux_rss {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin (m + 1) → ℕ → ℝ)
    (A : Fin m → ℝ) : ℝ :=
  ∑ j ∈ js, ω j * (∑ i, A i * v i.castSucc j - v (Fin.last m) j) ^ 2

/-- Reordering a triple sum. -/
lemma chRH_aux_sum3 {α β : Type*} [Fintype α] [Fintype β] (js : Finset ℕ) (f : α → β → ℕ → ℝ) :
    ∑ a, ∑ b, ∑ j ∈ js, f a b j = ∑ j ∈ js, ∑ a, ∑ b, f a b j := by
  calc ∑ a, ∑ b, ∑ j ∈ js, f a b j = ∑ a, ∑ j ∈ js, ∑ b, f a b j :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
    _ = ∑ j ∈ js, ∑ a, ∑ b, f a b j := Finset.sum_comm

/-- The quadratic form of a Gram matrix. -/
lemma chRH_aux_gram_quad {n : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin n → ℕ → ℝ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (chRH_aux_gram js ω v *ᵥ x) = ∑ j ∈ js, ω j * (∑ a, x a * v a j) ^ 2 := by
  have e1 : x ⬝ᵥ (chRH_aux_gram js ω v *ᵥ x) =
      ∑ a, ∑ b, ∑ j ∈ js, x a * (ω j * v a j * v b j * x b) := by
    simp only [dotProduct, Matrix.mulVec, chRH_aux_gram, Matrix.of_apply, Finset.mul_sum,
      Finset.sum_mul]
  have e2 : ∑ j ∈ js, ω j * (∑ a, x a * v a j) ^ 2 =
      ∑ j ∈ js, ∑ a, ∑ b, x a * (ω j * v a j * v b j * x b) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  rw [e1, e2]
  exact chRH_aux_sum3 js fun a b j ↦ x a * (ω j * v a j * v b j * x b)

/-- A singular Gram matrix of the columns makes the bordered Gram matrix singular. -/
lemma chRH_aux_det_zero {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 0 ≤ ω j)
    (v : Fin (m + 1) → ℕ → ℝ)
    (h : (chRH_aux_gram js ω fun i ↦ v i.castSucc).det = 0) :
    (chRH_aux_gram js ω v).det = 0 := by
  classical
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  have hq := chRH_aux_gram_quad js ω (fun i ↦ v i.castSucc) x
  rw [hx, dotProduct_zero] at hq
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hω j) (sq_nonneg _)).1 hq.symm
  have hzero : ∀ j ∈ js, ω j * ∑ a, x a * v a.castSucc j = 0 := by
    intro j hj
    have := hterm j hj
    rcases mul_eq_zero.1 this with h1 | h1
    · rw [h1, zero_mul]
    · rw [pow_eq_zero_iff two_ne_zero] at h1
      rw [h1, mul_zero]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨Fin.snoc x 0, ?_, ?_⟩
  · intro hz
    apply hx0
    funext i
    have := congrFun hz i.castSucc
    simpa [Fin.snoc_castSucc] using this
  · funext a
    show ∑ b, chRH_aux_gram js ω v a b * Fin.snoc (α := fun _ ↦ ℝ) x 0 b = 0
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_zero, add_zero]
    have e : ∀ i : Fin m, chRH_aux_gram js ω v a i.castSucc * x i =
        ∑ j ∈ js, v a j * (ω j * (x i * v i.castSucc j)) := by
      intro i
      simp only [chRH_aux_gram, Matrix.of_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [e]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, hzero j hj, mul_zero]

/-- A change of basis `v'_b = Σ_a E_{ab} v_a` transforms the Gram matrix to `Eᵀ G E`. -/
lemma chRH_aux_gram_transform {n : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin n → ℕ → ℝ)
    (E : Matrix (Fin n) (Fin n) ℝ) :
    chRH_aux_gram js ω (fun b j ↦ ∑ a, E a b * v a j) = Eᵀ * chRH_aux_gram js ω v * E := by
  ext a b
  simp only [chRH_aux_gram, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [chRH_aux_sum3 js fun d c j ↦ E c a * (ω j * v c j * v d j) * E d b]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- The column operation that subtracts `Σ_i A_i v_i` from the last vector. -/
def chRH_aux_shear {m : ℕ} (A : Fin m → ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun a b ↦ Fin.lastCases (Fin.lastCases 1 (fun i ↦ -A i) a)
    (fun k ↦ if a = k.castSucc then 1 else 0) b

/-- The shear has determinant one. -/
lemma chRH_aux_shear_det {m : ℕ} (A : Fin m → ℝ) : (chRH_aux_shear A).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · rw [Fin.prod_univ_castSucc]
    simp [chRH_aux_shear]
  · intro a b hab
    induction b using Fin.lastCases with
    | last => exact absurd hab (not_lt.2 (Fin.le_last a))
    | cast k =>
      simp only [chRH_aux_shear, Matrix.of_apply, Fin.lastCases_castSucc]
      split_ifs with h
      · subst h
        exact (lt_irrefl _ hab).elim
      · rfl

/-- The vectors after the shear: the last one is the residual `y - Σ_i A_i v_i`. -/
lemma chRH_aux_shear_vec {m : ℕ} (A : Fin m → ℝ) (v : Fin (m + 1) → ℕ → ℝ) (b : Fin (m + 1))
    (j : ℕ) : ∑ a, chRH_aux_shear A a b * v a j =
      Fin.lastCases (v (Fin.last m) j - ∑ i, A i * v i.castSucc j) (fun k ↦ v k.castSucc j) b := by
  induction b using Fin.lastCases with
  | last =>
    simp only [chRH_aux_shear, Matrix.of_apply, Fin.lastCases_last, Fin.sum_univ_castSucc,
      Fin.lastCases_castSucc]
    simp only [neg_mul, Finset.sum_neg_distrib, one_mul]
    ring
  | cast k =>
    simp only [chRH_aux_shear, Matrix.of_apply, Fin.lastCases_castSucc, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The normal equations `P A = q` in residual form. -/
lemma chRH_aux_normal {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin (m + 1) → ℕ → ℝ)
    (A : Fin m → ℝ)
    (hA : (chRH_aux_gram js ω fun i ↦ v i.castSucc) *ᵥ A =
      fun i : Fin m ↦ ∑ j ∈ js, ω j * v i.castSucc j * v (Fin.last m) j) (i : Fin m) :
    ∑ j ∈ js, ω j * v i.castSucc j * (∑ k, A k * v k.castSucc j - v (Fin.last m) j) = 0 := by
  have h := congrFun hA i
  simp only [Matrix.mulVec, dotProduct, chRH_aux_gram, Matrix.of_apply, Finset.sum_mul] at h
  rw [Finset.sum_comm] at h
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [← h]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Least squares by Gram determinants: when the Gram matrix of the columns is invertible, some
amplitudes `A` satisfy the normal equations and `det G = det P · rss(A)`. -/
lemma chRH_aux_det_opt {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (v : Fin (m + 1) → ℕ → ℝ)
    (h : (chRH_aux_gram js ω fun i ↦ v i.castSucc).det ≠ 0) :
    ∃ A : Fin m → ℝ,
      (∀ i : Fin m,
        ∑ j ∈ js, ω j * v i.castSucc j * (∑ k, A k * v k.castSucc j - v (Fin.last m) j) = 0)
      ∧ (chRH_aux_gram js ω v).det =
        (chRH_aux_gram js ω fun i ↦ v i.castSucc).det * chRH_aux_rss js ω v A := by
  classical
  set P := chRH_aux_gram js ω fun i ↦ v i.castSucc with hP
  set q : Fin m → ℝ := fun i ↦ ∑ j ∈ js, ω j * v i.castSucc j * v (Fin.last m) j with hq
  set A := P⁻¹ *ᵥ q with hAdef
  have hA : P *ᵥ A = q := by
    rw [hAdef, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h),
      Matrix.one_mulVec]
  have hN := chRH_aux_normal js ω v A hA
  refine ⟨A, hN, ?_⟩
  set E := chRH_aux_shear A
  have hG : chRH_aux_gram js ω (fun b j ↦ ∑ a, E a b * v a j) =
      Eᵀ * chRH_aux_gram js ω v * E := chRH_aux_gram_transform js ω v E
  have hdet : (chRH_aux_gram js ω (fun b j ↦ ∑ a, E a b * v a j)).det =
      (chRH_aux_gram js ω v).det := by
    rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, chRH_aux_shear_det]
    ring
  rw [← hdet]
  set G' := chRH_aux_gram js ω (fun b j ↦ ∑ a, E a b * v a j) with hG'
  have hv : ∀ b j, ∑ a, E a b * v a j =
      Fin.lastCases (v (Fin.last m) j - ∑ i, A i * v i.castSucc j) (fun k ↦ v k.castSucc j) b :=
    fun b j ↦ chRH_aux_shear_vec A v b j
  rw [Matrix.det_succ_column G' (Fin.last m), Fin.sum_univ_castSucc]
  have hcol : ∀ i : Fin m, G' i.castSucc (Fin.last m) = 0 := by
    intro i
    simp only [hG', chRH_aux_gram, Matrix.of_apply, hv, Fin.lastCases_castSucc,
      Fin.lastCases_last]
    rw [← neg_eq_zero, ← hN i, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last]
  have hsub : G'.submatrix Fin.castSucc Fin.castSucc = P := by
    ext a b
    simp only [Matrix.submatrix_apply, hG', hP, chRH_aux_gram, Matrix.of_apply, hv,
      Fin.lastCases_castSucc]
  have hll : G' (Fin.last m) (Fin.last m) = chRH_aux_rss js ω v A := by
    simp only [hG', chRH_aux_gram, Matrix.of_apply, hv, Fin.lastCases_last, chRH_aux_rss]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsub, hll, Fin.val_last, ← two_mul, pow_mul]
  norm_num
  ring

/-- The residual sum of squares is nonnegative. -/
lemma chRH_aux_rss_nonneg {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 0 ≤ ω j)
    (v : Fin (m + 1) → ℕ → ℝ) (A : Fin m → ℝ) : 0 ≤ chRH_aux_rss js ω v A :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (sq_nonneg _)

/-- Amplitudes satisfying the normal equations minimise the residual sum of squares. -/
lemma chRH_aux_rss_min {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 0 ≤ ω j)
    (v : Fin (m + 1) → ℕ → ℝ) (A₀ : Fin m → ℝ)
    (hN : ∀ i : Fin m, ∑ j ∈ js, ω j * v i.castSucc j *
      (∑ k, A₀ k * v k.castSucc j - v (Fin.last m) j) = 0) (A : Fin m → ℝ) :
    chRH_aux_rss js ω v A₀ ≤ chRH_aux_rss js ω v A := by
  set e : ℕ → ℝ := fun j ↦ ∑ k, A₀ k * v k.castSucc j - v (Fin.last m) j
  set d : ℕ → ℝ := fun j ↦ ∑ k, (A k - A₀ k) * v k.castSucc j
  have hcross : ∑ j ∈ js, ω j * e j * d j = 0 := by
    have : ∑ j ∈ js, ω j * e j * d j =
        ∑ i, (A i - A₀ i) * ∑ j ∈ js, ω j * v i.castSucc j * e j := by
      simp only [d, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [this]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [hN i, mul_zero]
  have hsplit : chRH_aux_rss js ω v A =
      chRH_aux_rss js ω v A₀ + 2 * (∑ j ∈ js, ω j * e j * d j) + ∑ j ∈ js, ω j * d j ^ 2 := by
    simp only [chRH_aux_rss, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : ∑ i, A i * v i.castSucc j - v (Fin.last m) j = e j + d j := by
      simp only [e, d, sub_mul, Finset.sum_sub_distrib]
      ring
    rw [this]
    simp only [e]
    ring
  rw [hsplit, hcross, mul_zero, add_zero]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hω j) (sq_nonneg _))

/-- Gram determinants are nonnegative. -/
lemma chRH_aux_det_nonneg (js : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 0 ≤ ω j) :
    ∀ (n : ℕ) (v : Fin n → ℕ → ℝ), 0 ≤ (chRH_aux_gram js ω v).det := by
  intro n
  induction n with
  | zero => intro v; simp
  | succ m ih =>
    intro v
    by_cases h : (chRH_aux_gram js ω fun i ↦ v i.castSucc).det = 0
    · rw [chRH_aux_det_zero js ω hω v h]
    · obtain ⟨A, -, hA⟩ := chRH_aux_det_opt js ω v h
      rw [hA]
      exact mul_nonneg (ih _) (chRH_aux_rss_nonneg js ω hω v A)

/-- The Gram-determinant bound: `det G ≤ det P · rss(A)` for every amplitude vector. -/
lemma chRH_aux_det_le {m : ℕ} (js : Finset ℕ) (ω : ℕ → ℝ) (hω : ∀ j, 0 ≤ ω j)
    (v : Fin (m + 1) → ℕ → ℝ) (A : Fin m → ℝ) :
    (chRH_aux_gram js ω v).det ≤
      (chRH_aux_gram js ω fun i ↦ v i.castSucc).det * chRH_aux_rss js ω v A := by
  by_cases h : (chRH_aux_gram js ω fun i ↦ v i.castSucc).det = 0
  · rw [chRH_aux_det_zero js ω hω v h, h, zero_mul]
  · obtain ⟨A₀, hN, hA⟩ := chRH_aux_det_opt js ω v h
    rw [hA]
    exact mul_le_mul_of_nonneg_left (chRH_aux_rss_min js ω hω v A₀ hN A)
      (chRH_aux_det_nonneg js ω hω m _)

/-! ### Determinants of list matrices of integer polynomials -/

/-- The minor of a list matrix without its first row and its column `c`. -/
def chRH_aux_minor (M : List (List (List ℤ))) (c : ℕ) : List (List (List ℤ)) :=
  (M.drop 1).map fun row ↦ row.eraseIdx c

/-- The determinant of an `n × n` list matrix of integer polynomials (Laplace expansion along the
first row). -/
def chRH_aux_detP : ℕ → List (List (List ℤ)) → List ℤ
  | 0, _ => [1]
  | n + 1, M => (List.range (n + 1)).foldr (fun c acc ↦
      chNH_aux_addZ (chNH_aux_smulZ ((-1) ^ c) (chNH_aux_mulZ ((M.getD 0 []).getD c [])
        (chRH_aux_detP n (chRH_aux_minor M c)))) acc) []

/-- The real matrix of the values at `x` of an `n × n` list matrix. -/
def chRH_aux_valM (n : ℕ) (M : List (List (List ℤ))) (x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ chNH_aux_evZ ((M.getD i []).getD j []) x

/-- The value of a fold of sums. -/
lemma chRH_aux_evZ_foldr_add (l : List ℕ) (f : ℕ → List ℤ) (x : ℝ) :
    chNH_aux_evZ (l.foldr (fun c acc ↦ chNH_aux_addZ (f c) acc) []) x =
      (l.map fun c ↦ chNH_aux_evZ (f c) x).sum := by
  induction l with
  | nil => simp
  | cons c l ih => simp [chNH_aux_evZ_addZ, ih]

/-- The entries of a minor. -/
lemma chRH_aux_minor_getD (M : List (List (List ℤ))) (c i k : ℕ) :
    ((chRH_aux_minor M c).getD i []).getD k [] =
      (M.getD (i + 1) []).getD (if k < c then k else k + 1) [] := by
  simp only [chRH_aux_minor, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_drop]
  rw [Nat.add_comm 1 i]
  rcases h : M[i + 1]? with _ | row
  · simp
  · simp [List.getElem?_eraseIdx]
    split_ifs <;> rfl

/-- The value of `j.succAbove k`. -/
lemma chRH_aux_succAbove_val {n : ℕ} (j : Fin (n + 1)) (k : Fin n) :
    ((j.succAbove k : Fin (n + 1)) : ℕ) = if (k : ℕ) < j then (k : ℕ) else (k : ℕ) + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Fin.lt_def.1 h1) h2
  · exact absurd (Fin.lt_def.2 h2) h1
  · rfl

/-- The list determinant evaluates to the determinant of the values. -/
lemma chRH_aux_evZ_detP (x : ℝ) :
    ∀ (n : ℕ) (M : List (List (List ℤ))),
      chNH_aux_evZ (chRH_aux_detP n M) x = (chRH_aux_valM n M x).det := by
  intro n
  induction n with
  | zero => intro M; simp [chRH_aux_detP]
  | succ n ih =>
    intro M
    rw [chRH_aux_detP, chRH_aux_evZ_foldr_add, Matrix.det_succ_row_zero,
      ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chNH_aux_evZ_smulZ, chNH_aux_evZ_mulZ, ih]
    have hsub : chRH_aux_valM n (chRH_aux_minor M j) x =
        (chRH_aux_valM (n + 1) M x).submatrix Fin.succ j.succAbove := by
      ext a b
      simp only [chRH_aux_valM, Matrix.of_apply, Matrix.submatrix_apply, chRH_aux_minor_getD,
        Fin.val_succ, chRH_aux_succAbove_val]
    rw [hsub]
    simp only [chRH_aux_valM, Matrix.of_apply, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Fin.val_zero]
    ring

/-! ### The integer data of a fit -/

/-- A fit of the specific-heat family in rational form: `tanh K_c`, the correction exponents as
`20 δ`, the window and the kind of residuals. -/
structure chRH_aux_Key where
  /-- The value of `tanh K_c`. -/
  vq : ℚ
  /-- The correction exponents times `20`. -/
  ns : List ℤ
  /-- The number of fitted coefficients. -/
  w : ℕ
  /-- Relative (`true`) or absolute (`false`) residuals. -/
  rel : Bool
  deriving DecidableEq

/-- The fit of the family with these parameters. -/
def chRH_aux_Key.toFit (k : chRH_aux_Key) : HeatFit :=
  ⟨(k.vq : ℝ), k.ns.map fun n : ℤ ↦ (n : ℝ) / 20, k.w, k.rel⟩

/-- The fitted orders `17 - w, …, 16`. -/
def chRH_aux_rows (w : ℕ) : List ℕ := (List.range w).map fun i ↦ 17 - w + i

/-- `∏_{i < j - 2} (t + 20 (i + 2) - n)`, a polynomial in `t = 20 α`. -/
def chRH_aux_colP (n : ℤ) (j : ℕ) : List ℤ :=
  (List.range (j - 2)).foldr (fun (i : ℕ) acc ↦ chNH_aux_mulZ [20 * ((i : ℤ) + 2) - n, 1] acc) [1]

/-- The row scale `20^{16 - j} 16!/j!`. -/
def chRH_aux_scale (j : ℕ) : ℤ := 20 ^ (16 - j) * ((Nat.factorial 16 / Nat.factorial j : ℕ) : ℤ)

/-- The integer target `T · T_j`. -/
def chRH_aux_yp (vq : ℚ) (T j : ℕ) : ℤ := ((T : ℚ) * chNH_aux_Tq vq j).num

/-- The common scale `Φ` of the residuals: `T²` (absolute) or `lcm_j (T T_j)²` (relative). -/
def chRH_aux_phi (k : chRH_aux_Key) (T : ℕ) : ℤ :=
  if k.rel then
    (((chRH_aux_rows k.w).foldr
      (fun j acc ↦ Nat.lcm ((chRH_aux_yp k.vq T j).natAbs ^ 2) acc) 1 : ℕ) : ℤ)
  else (T : ℤ) ^ 2

/-- The integer weight of row `j`: `1` (absolute) or `Φ / (T T_j)²` (relative). -/
def chRH_aux_om (k : chRH_aux_Key) (T j : ℕ) : ℤ :=
  if k.rel then chRH_aux_phi k T / chRH_aux_yp k.vq T j ^ 2 else 1

/-- The vectors of the integer problem: the scaled rescaled columns (`a < m`) and the targets. -/
def chRH_aux_vecZ (k : chRH_aux_Key) (T a j : ℕ) : List ℤ :=
  if a < k.ns.length then chNH_aux_smulZ (chRH_aux_scale j) (chRH_aux_colP (k.ns.getD a 0) j)
  else [chRH_aux_yp k.vq T j]

/-- An entry `Σ_j ω_j v_a(j) v_b(j)` of the integer Gram matrix. -/
def chRH_aux_gramRaw (k : chRH_aux_Key) (T a b : ℕ) : List ℤ :=
  (chRH_aux_rows k.w).foldr (fun j acc ↦ chNH_aux_addZ (chNH_aux_smulZ (chRH_aux_om k T j)
    (chNH_aux_mulZ (chRH_aux_vecZ k T a j) (chRH_aux_vecZ k T b j))) acc) []

/-- An entry of the integer Gram matrix, computed once for each unordered pair. -/
def chRH_aux_gramZ (k : chRH_aux_Key) (T a b : ℕ) : List ℤ :=
  if a ≤ b then chRH_aux_gramRaw k T a b else chRH_aux_gramRaw k T b a

/-- The leading `n × n` block of the integer Gram matrix. -/
def chRH_aux_gramL (k : chRH_aux_Key) (T n : ℕ) : List (List (List ℤ)) :=
  (List.range n).map fun a ↦ (List.range n).map fun b ↦ chRH_aux_gramZ k T a b

/-- `det G`, the Gram determinant of the columns and the data, in `t = 20 α`. -/
def chRH_aux_numP (k : chRH_aux_Key) (T : ℕ) : List ℤ :=
  chRH_aux_detP (k.ns.length + 1) (chRH_aux_gramL k T (k.ns.length + 1))

/-- `det P`, the Gram determinant of the columns, in `t = 20 α`. -/
def chRH_aux_denP (k : chRH_aux_Key) (T : ℕ) : List ℤ :=
  chRH_aux_detP k.ns.length (chRH_aux_gramL k T k.ns.length)

/-- The real vectors of the integer problem at `t`. -/
def chRH_aux_vecR (k : chRH_aux_Key) (T : ℕ) (x : ℝ) : Fin (k.ns.length + 1) → ℕ → ℝ :=
  fun a j ↦ chNH_aux_evZ (chRH_aux_vecZ k T a j) x

/-- The real weights. -/
def chRH_aux_omR (k : chRH_aux_Key) (T : ℕ) : ℕ → ℝ := fun j ↦ (chRH_aux_om k T j : ℝ)

/-- The rows as a finite set. -/
lemma chRH_aux_rows_nodup (w : ℕ) : (chRH_aux_rows w).Nodup :=
  List.nodup_range.map fun a b h ↦ by simpa using h

/-- The value of an integer Gram entry. -/
lemma chRH_aux_evZ_gramRaw (k : chRH_aux_Key) (T a b : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_gramRaw k T a b) x = ∑ j ∈ (chRH_aux_rows k.w).toFinset,
      (chRH_aux_om k T j : ℝ) * chNH_aux_evZ (chRH_aux_vecZ k T a j) x *
        chNH_aux_evZ (chRH_aux_vecZ k T b j) x := by
  rw [chRH_aux_gramRaw, chRH_aux_evZ_foldr_add, List.sum_toFinset _ (chRH_aux_rows_nodup _)]
  simp only [chNH_aux_evZ_smulZ, chNH_aux_evZ_mulZ, mul_assoc]

/-- The value of a symmetrised integer Gram entry. -/
lemma chRH_aux_evZ_gramZ (k : chRH_aux_Key) (T a b : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_gramZ k T a b) x = ∑ j ∈ (chRH_aux_rows k.w).toFinset,
      (chRH_aux_om k T j : ℝ) * chNH_aux_evZ (chRH_aux_vecZ k T a j) x *
        chNH_aux_evZ (chRH_aux_vecZ k T b j) x := by
  unfold chRH_aux_gramZ
  split_ifs
  · exact chRH_aux_evZ_gramRaw k T a b x
  · rw [chRH_aux_evZ_gramRaw]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The entries of the list Gram matrix. -/
lemma chRH_aux_gramL_getD (k : chRH_aux_Key) (T n a b : ℕ) (ha : a < n) (hb : b < n) :
    ((chRH_aux_gramL k T n).getD a []).getD b [] = chRH_aux_gramZ k T a b := by
  simp [chRH_aux_gramL, List.getD_eq_getElem?_getD, ha, hb]

/-- `det G` is the determinant of the real Gram matrix. -/
lemma chRH_aux_evZ_numP (k : chRH_aux_Key) (T : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_numP k T) x =
      (chRH_aux_gram (chRH_aux_rows k.w).toFinset (chRH_aux_omR k T) (chRH_aux_vecR k T x)).det
    := by
  rw [chRH_aux_numP, chRH_aux_evZ_detP]
  congr 1
  ext a b
  simp only [chRH_aux_valM, Matrix.of_apply, chRH_aux_gramL_getD k T _ a b a.2 b.2,
    chRH_aux_evZ_gramZ, chRH_aux_gram, chRH_aux_omR, chRH_aux_vecR]

/-- `det P` is the determinant of the real Gram matrix of the columns. -/
lemma chRH_aux_evZ_denP (k : chRH_aux_Key) (T : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_denP k T) x =
      (chRH_aux_gram (chRH_aux_rows k.w).toFinset (chRH_aux_omR k T)
        fun i ↦ chRH_aux_vecR k T x i.castSucc).det := by
  rw [chRH_aux_denP, chRH_aux_evZ_detP]
  congr 1
  ext a b
  simp only [chRH_aux_valM, Matrix.of_apply, chRH_aux_gramL_getD k T _ a b a.2 b.2,
    chRH_aux_evZ_gramZ, chRH_aux_gram, chRH_aux_omR, chRH_aux_vecR, Fin.val_castSucc]

/-! ### The profile of a fit through the integer problem -/

/-- The fitted orders as a finite set. -/
lemma chRH_aux_rows_toFinset (w : ℕ) (hw : w ≤ 17) :
    (chRH_aux_rows w).toFinset = Finset.Icc (17 - w) 16 := by
  ext j
  simp only [chRH_aux_rows, List.mem_toFinset, List.mem_map, List.mem_range, Finset.mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨j - (17 - w), by omega, by omega⟩

/-- The value of `chRH_aux_colP`. -/
lemma chRH_aux_evZ_colP (n : ℤ) (j : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_colP n j) x =
      ∏ i ∈ Finset.range (j - 2), (((20 * ((i : ℤ) + 2) - n : ℤ) : ℝ) + x) := by
  rw [chRH_aux_colP, chNH_aux_evZ_foldr, ← List.prod_toFinset _ List.nodup_range,
    List.toFinset_range]
  simp

/-- The basis function through the rescaled integer column: for `2 ≤ j ≤ 16`,
`heatBasis α (n/20) j = (α - n/20 + 1) · s_j P_{n,j}(20 α) / (20¹⁴ 16!)`. -/
lemma chRH_aux_basis_eq (α : ℝ) (n : ℤ) (j : ℕ) (hj2 : 2 ≤ j) (hj16 : j ≤ 16) :
    heatBasis α ((n : ℝ) / 20) j = (α - (n : ℝ) / 20 + 1) *
      ((chRH_aux_scale j : ℝ) * chNH_aux_evZ (chRH_aux_colP n j) (20 * α)) /
        (20 ^ 14 * (Nat.factorial 16 : ℝ)) := by
  have hdvd : Nat.factorial j ∣ Nat.factorial 16 := Nat.factorial_dvd_factorial hj16
  have hjf : (Nat.factorial j : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hcast : ((Nat.factorial 16 / Nat.factorial j : ℕ) : ℝ) =
      (Nat.factorial 16 : ℝ) / Nat.factorial j := Nat.cast_div hdvd hjf
  have hprod : ∏ i ∈ Finset.range (j - 2), (((20 * ((i : ℤ) + 2) - n : ℤ) : ℝ) + 20 * α) =
      20 ^ (j - 2) * ∏ i ∈ Finset.range (j - 2), (α - (n : ℝ) / 20 + (((i + 1 : ℕ) : ℝ) + 1)) := by
    have e : ∀ i ∈ Finset.range (j - 2), (((20 * ((i : ℤ) + 2) - n : ℤ) : ℝ) + 20 * α) =
        20 * (α - (n : ℝ) / 20 + (((i + 1 : ℕ) : ℝ) + 1)) := by
      intro i _
      push_cast
      ring
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  have hsplit : heatBasis α ((n : ℝ) / 20) j = (α - (n : ℝ) / 20 + 1) *
      (∏ i ∈ Finset.range (j - 2), (α - (n : ℝ) / 20 + (((i + 1 : ℕ) : ℝ) + 1))) /
        (Nat.factorial j : ℝ) := by
    rw [heatBasis, show j - 1 = j - 2 + 1 by omega, Finset.prod_range_succ']
    push_cast
    ring
  rw [hsplit, chRH_aux_evZ_colP, hprod, chRH_aux_scale, Int.cast_mul, Int.cast_pow,
    Int.cast_natCast, hcast]
  have h20 : (20 : ℝ) ^ (16 - j) * 20 ^ (j - 2) = 20 ^ 14 := by
    rw [← pow_add]
    congr 1
    omega
  field_simp
  rw [← h20]
  ring

/-- The fitted coefficient through the integer target. -/
lemma chRH_aux_target_eq (vq : ℚ) (T j : ℕ) (hT : 0 < T) (hj : 2 * j ≤ 32)
    (hden : ((T : ℚ) * chNH_aux_Tq vq j).den = 1) :
    heatTarget (vq : ℝ) j = (chRH_aux_yp vq T j : ℝ) / T := by
  have h : ((chRH_aux_yp vq T j : ℤ) : ℚ) = (T : ℚ) * chNH_aux_Tq vq j :=
    Rat.intCast_num_of_den_eq_one hden
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at h'
  rw [chNH_aux_target_cast vq j hj, h']
  have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp

/-- The entries of the correction list. -/
lemma chRH_aux_get_ns (ns : List ℤ) (i : Fin ns.length) :
    (ns.map fun n : ℤ ↦ (n : ℝ) / 20).get (Fin.cast (List.length_map _).symm i) =
      (ns.getD i 0 : ℝ) / 20 := by
  simp [List.getD_eq_getElem?_getD]

/-- The amplitudes of the integer problem: `T (α - δ_i + 1) A_i / (20¹⁴ 16!)`. -/
def chRH_aux_amp (k : chRH_aux_Key) (T : ℕ) (α : ℝ)
    (A : Fin (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20).length → ℝ) : Fin k.ns.length → ℝ :=
  fun i ↦ T * (α - (k.ns.getD i 0 : ℝ) / 20 + 1) * A (Fin.cast (List.length_map _).symm i) /
    (20 ^ 14 * (Nat.factorial 16 : ℝ))

/-- The hypotheses on the integer data of a fit that the kernel checks. -/
structure chRH_aux_Valid (k : chRH_aux_Key) (T : ℕ) : Prop where
  w_pos : 1 ≤ k.w
  w_le : k.w ≤ 15
  T_pos : 0 < T
  den : ∀ j ∈ chRH_aux_rows k.w, ((T : ℚ) * chNH_aux_Tq k.vq j).den = 1
  phi_pos : 0 < chRH_aux_phi k T
  rel_ok : k.rel = true → ∀ j ∈ chRH_aux_rows k.w,
    chRH_aux_yp k.vq T j ≠ 0 ∧ chRH_aux_om k T j * chRH_aux_yp k.vq T j ^ 2 = chRH_aux_phi k T

/-- The weights are nonnegative. -/
lemma chRH_aux_om_nonneg (k : chRH_aux_Key) (T j : ℕ) : 0 ≤ chRH_aux_om k T j := by
  unfold chRH_aux_om chRH_aux_phi
  split_ifs
  · exact Int.ediv_nonneg (Int.natCast_nonneg _) (sq_nonneg _)
  · exact zero_le_one

/-- The residual sum of squares of the fit is that of the integer problem divided by `Φ`. -/
lemma chRH_aux_rss_eq (k : chRH_aux_Key) (T : ℕ) (hv : chRH_aux_Valid k T) (α : ℝ)
    (A : Fin (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20).length → ℝ) :
    heatRSS k.vq α (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20) (Finset.Icc (17 - k.w) 16) k.rel A =
      chRH_aux_rss (chRH_aux_rows k.w).toFinset (chRH_aux_omR k T) (chRH_aux_vecR k T (20 * α))
        (chRH_aux_amp k T α A) / chRH_aux_phi k T := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast hv.T_pos.ne'
  have hK : (20 ^ 14 * (Nat.factorial 16 : ℝ)) ≠ 0 := by positivity
  have hΦ : (chRH_aux_phi k T : ℝ) ≠ 0 := by exact_mod_cast hv.phi_pos.ne'
  rw [← chRH_aux_rows_toFinset k.w (by have := hv.w_le; omega), heatRSS, chRH_aux_rss,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjl : j ∈ chRH_aux_rows k.w := List.mem_toFinset.1 hj
  have hj2 : 2 ≤ j ∧ j ≤ 16 := by
    simp only [chRH_aux_rows, List.mem_map, List.mem_range] at hjl
    obtain ⟨i, hi, rfl⟩ := hjl
    have := hv.w_pos
    have := hv.w_le
    omega
  have htarget := chRH_aux_target_eq k.vq T j hv.T_pos (by omega) (hv.den j hjl)
  -- the fitted combination through the integer columns
  have hsum : ∑ i, A i * heatBasis α ((k.ns.map fun n : ℤ ↦ (n : ℝ) / 20).get i) j =
      (∑ i : Fin k.ns.length, chRH_aux_amp k T α A i *
        chRH_aux_vecR k T (20 * α) i.castSucc j) / T := by
    rw [← Fin.sum_congr' _ (List.length_map _).symm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [chRH_aux_get_ns, chRH_aux_basis_eq α _ j hj2.1 hj2.2]
    simp only [chRH_aux_amp, chRH_aux_vecR, Fin.val_castSucc, chRH_aux_vecZ, i.2, ↓reduceIte,
      chNH_aux_evZ_smulZ]
    field_simp
  have hlast : chRH_aux_vecR k T (20 * α) (Fin.last k.ns.length) j = chRH_aux_yp k.vq T j := by
    simp [chRH_aux_vecR, chRH_aux_vecZ]
  rw [hsum, hlast, htarget]
  cases hrel : k.rel
  · simp only [Bool.false_eq_true, ↓reduceIte, div_one, chRH_aux_omR, chRH_aux_om, hrel,
      chRH_aux_phi]
    push_cast
    field_simp
  · obtain ⟨hy, hom⟩ := hv.rel_ok hrel j hjl
    have hy' : (chRH_aux_yp k.vq T j : ℝ) ≠ 0 := by exact_mod_cast hy
    have hom' : (chRH_aux_om k T j : ℝ) * (chRH_aux_yp k.vq T j : ℝ) ^ 2 =
        chRH_aux_phi k T := by exact_mod_cast hom
    have hω : (chRH_aux_om k T j : ℝ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hom'
      exact hΦ hom'.symm
    simp only [↓reduceIte, chRH_aux_omR]
    rw [← hom']
    field_simp

/-- The weights are nonnegative (real form). -/
lemma chRH_aux_omR_nonneg (k : chRH_aux_Key) (T : ℕ) (j : ℕ) : 0 ≤ chRH_aux_omR k T j := by
  unfold chRH_aux_omR
  exact_mod_cast chRH_aux_om_nonneg k T j

/-- The lower bound `det G ≤ Φ det P · rss(A)` for every amplitude vector of the fit. -/
lemma chRH_aux_lower (k : chRH_aux_Key) (T : ℕ) (hv : chRH_aux_Valid k T) (α : ℝ)
    (A : Fin (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20).length → ℝ) :
    chNH_aux_evZ (chRH_aux_numP k T) (20 * α) ≤ (chRH_aux_phi k T : ℝ) *
      chNH_aux_evZ (chRH_aux_denP k T) (20 * α) *
        heatRSS k.vq α (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20) (Finset.Icc (17 - k.w) 16) k.rel A := by
  have hΦ : (chRH_aux_phi k T : ℝ) ≠ 0 := by exact_mod_cast hv.phi_pos.ne'
  rw [chRH_aux_evZ_numP, chRH_aux_evZ_denP, chRH_aux_rss_eq k T hv α A]
  refine (chRH_aux_det_le _ _ (chRH_aux_omR_nonneg k T) _ (chRH_aux_amp k T α A)).trans
    (le_of_eq ?_)
  field_simp

/-- Where `det P ≠ 0` and no factor `α - δ + 1` vanishes, the bound is attained. -/
lemma chRH_aux_attained (k : chRH_aux_Key) (T : ℕ) (hv : chRH_aux_Valid k T) (α : ℝ)
    (hD : chNH_aux_evZ (chRH_aux_denP k T) (20 * α) ≠ 0)
    (hfac : ∀ i < k.ns.length, α - (k.ns.getD i 0 : ℝ) / 20 + 1 ≠ 0) :
    ∃ A, (chRH_aux_phi k T : ℝ) * chNH_aux_evZ (chRH_aux_denP k T) (20 * α) *
      heatRSS k.vq α (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20) (Finset.Icc (17 - k.w) 16) k.rel A =
        chNH_aux_evZ (chRH_aux_numP k T) (20 * α) := by
  have hΦ : (chRH_aux_phi k T : ℝ) ≠ 0 := by exact_mod_cast hv.phi_pos.ne'
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast hv.T_pos.ne'
  have hK : (20 ^ 14 * (Nat.factorial 16 : ℝ)) ≠ 0 := by positivity
  rw [chRH_aux_evZ_denP] at hD
  obtain ⟨A₀, -, hA₀⟩ := chRH_aux_det_opt _ _ _ hD
  have hlen : (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20).length = k.ns.length := List.length_map _
  refine ⟨fun i' ↦ A₀ (Fin.cast hlen i') * (20 ^ 14 * (Nat.factorial 16 : ℝ)) /
    (T * (α - (k.ns.getD i' 0 : ℝ) / 20 + 1)), ?_⟩
  have hamp : chRH_aux_amp k T α (fun i' ↦ A₀ (Fin.cast hlen i') *
      (20 ^ 14 * (Nat.factorial 16 : ℝ)) / (T * (α - (k.ns.getD i' 0 : ℝ) / 20 + 1))) = A₀ := by
    funext i
    have hf := hfac i i.2
    have hf' : α * 20 - (k.ns.getD i 0 : ℝ) + 20 ≠ 0 := by
      intro h0
      apply hf
      linarith
    simp only [chRH_aux_amp, Fin.val_cast, Fin.cast_cast, Fin.cast_eq_self]
    field_simp
  rw [chRH_aux_rss_eq k T hv α, hamp, chRH_aux_evZ_numP, chRH_aux_evZ_denP, hA₀]
  field_simp

/-- The profile of the fit of a key. -/
lemma chRH_aux_toFit_profile (k : chRH_aux_Key) (α : ℝ) : k.toFit.profile α =
    heatProfile (k.vq : ℝ) (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20) (Finset.Icc (17 - k.w) 16) k.rel α :=
  rfl

/-- The polynomial `u_D det G - u_N Φ det P`. -/
def chRH_aux_R (k : chRH_aux_Key) (T uN uD : ℕ) : List ℤ :=
  chNH_aux_addZ (chNH_aux_smulZ uD (chRH_aux_numP k T))
    (chNH_aux_smulZ (-((uN : ℤ) * chRH_aux_phi k T)) (chRH_aux_denP k T))

/-- The value of `chRH_aux_R`. -/
lemma chRH_aux_evZ_R (k : chRH_aux_Key) (T uN uD : ℕ) (x : ℝ) :
    chNH_aux_evZ (chRH_aux_R k T uN uD) x = uD * chNH_aux_evZ (chRH_aux_numP k T) x -
      uN * (chRH_aux_phi k T : ℝ) * chNH_aux_evZ (chRH_aux_denP k T) x := by
  simp only [chRH_aux_R, chNH_aux_evZ_addZ, chNH_aux_evZ_smulZ]
  push_cast
  ring

/-- `det P ≥ 0` at every point. -/
lemma chRH_aux_denP_nonneg (k : chRH_aux_Key) (T : ℕ) (x : ℝ) :
    0 ≤ chNH_aux_evZ (chRH_aux_denP k T) x := by
  rw [chRH_aux_evZ_denP]
  exact chRH_aux_det_nonneg _ _ (chRH_aux_omR_nonneg k T) _ _

/-- Where `R > 0`, the profile exceeds `U = u_N/u_D`. -/
lemma chRH_aux_profile_gt (k : chRH_aux_Key) (T uN uD : ℕ) (hv : chRH_aux_Valid k T)
    (huD : 0 < uD) (α : ℝ) (h : 0 < chNH_aux_evZ (chRH_aux_R k T uN uD) (20 * α)) :
    (uN : ℝ) / uD < k.toFit.profile α := by
  have hΦ : (0 : ℝ) < chRH_aux_phi k T := by exact_mod_cast hv.phi_pos
  have huD' : (0 : ℝ) < uD := by exact_mod_cast huD
  rw [chRH_aux_evZ_R] at h
  set N := chNH_aux_evZ (chRH_aux_numP k T) (20 * α)
  set D := chNH_aux_evZ (chRH_aux_denP k T) (20 * α)
  have hD0 : 0 ≤ D := chRH_aux_denP_nonneg k T _
  have hD : 0 < D := by
    rcases hD0.eq_or_lt with h0 | h0
    · exfalso
      have hN : N = 0 := by
        simp only [N, chRH_aux_evZ_numP]
        refine chRH_aux_det_zero _ _ (chRH_aux_omR_nonneg k T) _ ?_
        rw [← chRH_aux_evZ_denP]
        exact h0.symm
      rw [hN, ← h0] at h
      simp at h
    · exact h0
  have hpos : 0 < (chRH_aux_phi k T : ℝ) * D := mul_pos hΦ hD
  rw [chRH_aux_toFit_profile]
  have hlow : N / ((chRH_aux_phi k T : ℝ) * D) ≤ heatProfile (k.vq : ℝ)
      (k.ns.map fun n : ℤ ↦ (n : ℝ) / 20) (Finset.Icc (17 - k.w) 16) k.rel α := by
    refine chNH_aux_le_profile fun A ↦ ?_
    rw [div_le_iff₀ hpos]
    have := chRH_aux_lower k T hv α A
    linarith
  refine lt_of_lt_of_le ?_ hlow
  rw [div_lt_div_iff₀ huD' hpos]
  linarith

/-- Where `det P > 0` and no factor vanishes, the profile is `det G / (Φ det P)`. -/
lemma chRH_aux_profile_eq (k : chRH_aux_Key) (T : ℕ) (hv : chRH_aux_Valid k T) (α : ℝ)
    (hD : 0 < chNH_aux_evZ (chRH_aux_denP k T) (20 * α))
    (hfac : ∀ i < k.ns.length, α - (k.ns.getD i 0 : ℝ) / 20 + 1 ≠ 0) :
    k.toFit.profile α = chNH_aux_evZ (chRH_aux_numP k T) (20 * α) /
      ((chRH_aux_phi k T : ℝ) * chNH_aux_evZ (chRH_aux_denP k T) (20 * α)) := by
  have hΦ : (0 : ℝ) < chRH_aux_phi k T := by exact_mod_cast hv.phi_pos
  have hpos := mul_pos hΦ hD
  rw [chRH_aux_toFit_profile]
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA⟩ := chRH_aux_attained k T hv α hD.ne' hfac
    refine (chNH_aux_profile_le _ _ _ _ _ A).trans (le_of_eq ?_)
    rw [eq_div_iff hpos.ne', ← hA]
    ring
  · refine chNH_aux_le_profile fun A ↦ ?_
    rw [div_le_iff₀ hpos]
    have := chRH_aux_lower k T hv α A
    linarith

/-! ### Positivity on cells by a Taylor shift -/

/-- The shift `q(τ) = Σ_k R_k (C + τ)^k s^{n-k}`, `s = 5·10¹⁰`, with the power of `s`. -/
def chRH_aux_shiftAux (R : List ℤ) (C : ℤ) : List ℤ × ℤ :=
  R.foldr (fun a qp ↦ (chNH_aux_addZ (chNH_aux_addZ (chNH_aux_smulZ C qp.1) (0 :: qp.1))
    [a * qp.2], qp.2 * 50000000000)) ([], 1)

/-- The Taylor shift of `R` to the centre `C` (in units of `10⁻¹²` of the exponent). -/
def chRH_aux_shift (R : List ℤ) (C : ℤ) : List ℤ := (chRH_aux_shiftAux R C).1

/-- The shift evaluates `R` at `(C + τ)/s`, up to a power of `s`. -/
lemma chRH_aux_shiftAux_spec (C : ℤ) (τ : ℝ) :
    ∀ R : List ℤ, (chRH_aux_shiftAux R C).2 = 50000000000 ^ R.length ∧
      chNH_aux_evZ (chRH_aux_shiftAux R C).1 τ * 50000000000 =
        50000000000 ^ R.length * chNH_aux_evZ R ((C + τ) / 50000000000) := by
  intro R
  induction R with
  | nil => simp [chRH_aux_shiftAux]
  | cons a R ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : chRH_aux_shiftAux (a :: R) C = (chNH_aux_addZ (chNH_aux_addZ
        (chNH_aux_smulZ C (chRH_aux_shiftAux R C).1) (0 :: (chRH_aux_shiftAux R C).1))
        [a * (chRH_aux_shiftAux R C).2], (chRH_aux_shiftAux R C).2 * 50000000000) := rfl
    rw [e]
    refine ⟨by rw [h1, List.length_cons, pow_succ], ?_⟩
    simp only [chNH_aux_evZ_addZ, chNH_aux_evZ_smulZ, chNH_aux_evZ_cons, chNH_aux_evZ_nil, h1,
      List.length_cons]
    push_cast
    have h2' := h2
    calc ((C : ℝ) * chNH_aux_evZ (chRH_aux_shiftAux R C).1 τ +
          (0 + τ * chNH_aux_evZ (chRH_aux_shiftAux R C).1 τ) +
          ((a : ℝ) * 50000000000 ^ R.length + τ * 0)) * 50000000000
        = (C + τ) * (chNH_aux_evZ (chRH_aux_shiftAux R C).1 τ * 50000000000) +
          a * 50000000000 ^ (R.length + 1) := by ring
      _ = 50000000000 ^ (R.length + 1) *
          (a + (C + τ) / 50000000000 * chNH_aux_evZ R ((C + τ) / 50000000000)) := by
        rw [h2']
        field_simp
        ring

/-- The value of a coefficient list at `0` is its constant term. -/
lemma chRH_aux_evZ_zero (q : List ℤ) : chNH_aux_evZ q 0 = q.headD 0 := by
  cases q <;> simp

/-- The check of one cell `[(C - r)/10¹², (C + r)/10¹²]`. -/
def chRH_aux_cellOK (R : List ℤ) (C r : ℤ) : Bool :=
  let q := chRH_aux_shift R C
  decide (r * chNH_aux_tailZ q.tail r < q.headD 0)

/-- On a checked cell, `R(20 α) > 0`. -/
lemma chRH_aux_cell_sound (R : List ℤ) (C r : ℤ) (h : chRH_aux_cellOK R C r = true) (α : ℝ)
    (h1 : ((C - r : ℤ) : ℝ) / 10 ^ 12 ≤ α) (h2 : α ≤ ((C + r : ℤ) : ℝ) / 10 ^ 12) :
    0 < chNH_aux_evZ R (20 * α) := by
  have hchk : r * chNH_aux_tailZ (chRH_aux_shift R C).tail r < (chRH_aux_shift R C).headD 0 := by
    simpa [chRH_aux_cellOK] using h
  set τ : ℝ := 10 ^ 12 * α - C with hτ
  have hx : |τ| ≤ r := by
    rw [div_le_iff₀ (by norm_num)] at h1
    rw [le_div_iff₀ (by norm_num)] at h2
    push_cast at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hq := chNH_aux_evZ_pos _ hx hchk
  have hs := (chRH_aux_shiftAux_spec C τ R).2
  have he : ((C : ℝ) + τ) / 50000000000 = 20 * α := by
    rw [hτ]
    ring
  rw [he] at hs
  have hpow : (0 : ℝ) < 50000000000 ^ R.length := by positivity
  have : 0 < (50000000000 : ℝ) ^ R.length * chNH_aux_evZ R (20 * α) := by
    rw [← hs]
    exact mul_pos hq (by norm_num)
  exact pos_of_mul_pos_right this hpow.le

/-- The check that the cells cover `[x, X1]` (units of `10⁻¹²`), in increasing order. -/
def chRH_aux_coverOK (R : List ℤ) : ℤ → ℤ → List (ℤ × ℤ) → Bool
  | x, X1, [] => decide (X1 < x)
  | x, X1, (C, r) :: cs =>
    decide (C - r ≤ x) && chRH_aux_cellOK R C r && chRH_aux_coverOK R (C + r) X1 cs

/-- A checked cover gives `R(20 α) > 0` on `[x/10¹², X1/10¹²]`. -/
theorem chRH_aux_cover_sound (R : List ℤ) : ∀ (cs : List (ℤ × ℤ)) (x X1 : ℤ),
    chRH_aux_coverOK R x X1 cs = true → ∀ α : ℝ, (x : ℝ) / 10 ^ 12 ≤ α →
      α ≤ (X1 : ℝ) / 10 ^ 12 → 0 < chNH_aux_evZ R (20 * α)
  | [], x, X1, h, α, h1, h2 => by
    simp only [chRH_aux_coverOK, decide_eq_true_eq] at h
    have : (X1 : ℝ) < x := by exact_mod_cast h
    have : (X1 : ℝ) / 10 ^ 12 < (x : ℝ) / 10 ^ 12 := by
      apply div_lt_div_of_pos_right this (by norm_num)
    linarith
  | (C, r) :: cs, x, X1, h, α, h1, h2 => by
    simp only [chRH_aux_coverOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hlo, hc⟩, hrest⟩ := h
    by_cases hα : α ≤ ((C + r : ℤ) : ℝ) / 10 ^ 12
    · refine chRH_aux_cell_sound R C r hc α (le_trans ?_ h1) hα
      have : ((C - r : ℤ) : ℝ) ≤ x := by exact_mod_cast hlo
      exact div_le_div_of_nonneg_right this (by norm_num)
    · exact chRH_aux_cover_sound R cs _ X1 hrest α (le_of_lt (not_le.1 hα)) h2

/-- A checked nonpositive value at the point `C/10¹²`. -/
lemma chRH_aux_point_sound (R : List ℤ) (C : ℤ) (h : (chRH_aux_shift R C).headD 0 ≤ 0) :
    chNH_aux_evZ R (20 * ((C : ℝ) / 10 ^ 12)) ≤ 0 := by
  have hs := (chRH_aux_shiftAux_spec C 0 R).2
  rw [add_zero, show (C : ℝ) / 50000000000 = 20 * ((C : ℝ) / 10 ^ 12) by ring] at hs
  have hq : chNH_aux_evZ (chRH_aux_shiftAux R C).1 0 ≤ 0 := by
    rw [chRH_aux_evZ_zero]
    exact_mod_cast h
  have hpow : (0 : ℝ) < 50000000000 ^ R.length := by positivity
  by_contra hc
  rw [not_le] at hc
  have : 0 < chNH_aux_evZ (chRH_aux_shiftAux R C).1 0 * 50000000000 := by
    rw [hs]
    exact mul_pos hpow hc
  nlinarith

/-- A coefficient list is continuous. -/
lemma chRH_aux_evZ_continuous (p : List ℤ) : Continuous (chNH_aux_evZ p) := by
  induction p with
  | nil => exact continuous_const
  | cons a p ih =>
    have e : chNH_aux_evZ (a :: p) = fun x ↦ (a : ℝ) + x * chNH_aux_evZ p x := by
      funext x
      rfl
    rw [e]
    exact continuous_const.add (continuous_id.mul ih)

/-! ### The certificate of one fit -/

/-- The scale making the targets of a fit integers: the lcm of their denominators. -/
def chRH_aux_Tnat (k : chRH_aux_Key) : ℕ :=
  (chRH_aux_rows k.w).foldr (fun j acc ↦ Nat.lcm (chNH_aux_Tq k.vq j).den acc) 1

/-- The certificate of one fit: the level `U = u_N/u_D`, the bracket `[A, B]` and the point `C_m`
(units of `10⁻¹²` of the exponent), and the cells covering `[-0.25, A]`, `[B, 0.42]` (where `U` is
beaten) and `[A, B]` (where `det P > 0`). -/
structure chRH_aux_Cert where
  /-- The fit. -/
  key : chRH_aux_Key
  /-- The numerator of the level `U`. -/
  uN : ℕ
  /-- The denominator of the level `U`. -/
  uD : ℕ
  /-- The left end of the bracket. -/
  A : ℤ
  /-- The right end of the bracket. -/
  B : ℤ
  /-- The point where the profile is at most `U`. -/
  Cm : ℤ
  /-- The cells covering `[-0.25, A]`. -/
  cl : List (ℤ × ℤ)
  /-- The cells covering `[B, 0.42]`. -/
  cr : List (ℤ × ℤ)
  /-- The cells covering `[A, B]` for `det P > 0`. -/
  cd : List (ℤ × ℤ)

/-- The scale of the targets of a certificate. -/
def chRH_aux_Cert.T (c : chRH_aux_Cert) : ℕ := chRH_aux_Tnat c.key

/-- The kernel check of a certificate. -/
def chRH_aux_check (c : chRH_aux_Cert) : Bool :=
  decide (1 ≤ c.key.w) && decide (c.key.w ≤ 15) && decide (0 < c.T) && decide (0 < c.uD) &&
    (chRH_aux_rows c.key.w).all (fun j ↦ decide (((c.T : ℚ) * chNH_aux_Tq c.key.vq j).den = 1)) &&
    decide (0 < chRH_aux_phi c.key c.T) &&
    (!c.key.rel || (chRH_aux_rows c.key.w).all fun j ↦
      decide (chRH_aux_yp c.key.vq c.T j ≠ 0) &&
      decide (chRH_aux_om c.key c.T j * chRH_aux_yp c.key.vq c.T j ^ 2 =
        chRH_aux_phi c.key c.T)) &&
    decide (-250000000000 ≤ c.A) && decide (c.A ≤ c.Cm) && decide (c.Cm ≤ c.B) &&
    decide (c.B ≤ 420000000000) &&
    c.key.ns.all (fun n ↦ decide (n * 1000000000000 < 20 * 1000000000000 + 20 * c.A)) &&
    chRH_aux_coverOK (chRH_aux_R c.key c.T c.uN c.uD) (-250000000000) c.A c.cl &&
    chRH_aux_coverOK (chRH_aux_R c.key c.T c.uN c.uD) c.B 420000000000 c.cr &&
    chRH_aux_coverOK (chRH_aux_denP c.key c.T) c.A c.B c.cd &&
    decide ((chRH_aux_shift (chRH_aux_R c.key c.T c.uN c.uD) c.Cm).headD 0 ≤ 0)

/-- A checked certificate locates the exponents of its fit: there is one, and all of them lie in
`(A/10¹², B/10¹²)`. -/
theorem chRH_aux_check_sound (c : chRH_aux_Cert) (h : chRH_aux_check c = true) :
    (∃ α ∈ Set.Ioo ((c.A : ℝ) / 10 ^ 12) ((c.B : ℝ) / 10 ^ 12), c.key.toFit.IsExponent α) ∧
      ∀ α, c.key.toFit.IsExponent α →
        α ∈ Set.Ioo ((c.A : ℝ) / 10 ^ 12) ((c.B : ℝ) / 10 ^ 12) := by
  simp only [chRH_aux_check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw1, hw2⟩, hT⟩, huD⟩, hden⟩, hphi⟩, hrel⟩, hA⟩, hAm⟩, hmB⟩, hB⟩,
    hns⟩, hcl⟩, hcr⟩, hcd⟩, hpt⟩ := h
  set k := c.key
  have hv : chRH_aux_Valid k c.T := by
    refine ⟨hw1, hw2, hT, hden, hphi, fun hr j hj ↦ ?_⟩
    rcases hrel with h0 | h0
    · rw [hr] at h0
      exact absurd h0 (by decide)
    · exact h0 j hj
  set a : ℝ := (c.A : ℝ) / 10 ^ 12 with ha
  set b : ℝ := (c.B : ℝ) / 10 ^ 12 with hb
  set m : ℝ := (c.Cm : ℝ) / 10 ^ 12 with hm
  set U : ℝ := (c.uN : ℝ) / c.uD with hU
  set f := k.toFit.profile with hf
  have hscan : heatScan = Set.Icc (((-250000000000 : ℤ) : ℝ) / 10 ^ 12)
      (((420000000000 : ℤ) : ℝ) / 10 ^ 12) := by
    rw [heatScan]
    norm_num
  have haS : ((-250000000000 : ℤ) : ℝ) / 10 ^ 12 ≤ a := by
    rw [ha]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hA) (by norm_num)
  have hbS : b ≤ ((420000000000 : ℤ) : ℝ) / 10 ^ 12 := by
    rw [hb]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hB) (by norm_num)
  have ham : a ≤ m := div_le_div_of_nonneg_right (by exact_mod_cast hAm) (by norm_num)
  have hmb : m ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hmB) (by norm_num)
  -- the profile beats `U` outside the bracket
  have hout : ∀ α ∈ heatScan, (α ≤ a ∨ b ≤ α) → U < f α := by
    intro α hα hab
    rw [hscan] at hα
    refine chRH_aux_profile_gt k c.T c.uN c.uD hv huD α ?_
    rcases hab with h1 | h1
    · exact chRH_aux_cover_sound _ c.cl _ _ hcl α hα.1 h1
    · exact chRH_aux_cover_sound _ c.cr _ _ hcr α h1 hα.2
  -- inside the bracket the profile is a quotient of polynomials
  have hD : ∀ α ∈ Set.Icc a b, 0 < chNH_aux_evZ (chRH_aux_denP k c.T) (20 * α) :=
    fun α hα ↦ chRH_aux_cover_sound _ c.cd _ _ hcd α hα.1 hα.2
  have hfac : ∀ α ∈ Set.Icc a b, ∀ i < k.ns.length, α - (k.ns.getD i 0 : ℝ) / 20 + 1 ≠ 0 := by
    intro α hα i hi
    have hn := hns (k.ns.getD i 0) (by
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi)
    have hn' : ((k.ns.getD i 0 : ℤ) : ℝ) * 1000000000000 <
        20 * 1000000000000 + 20 * (c.A : ℝ) := by exact_mod_cast hn
    have : a ≤ α := hα.1
    rw [ha] at this
    have h2 : (c.A : ℝ) ≤ 10 ^ 12 * α := by
      rw [div_le_iff₀ (by norm_num)] at this
      linarith
    intro h0
    nlinarith
  have heq : ∀ α ∈ Set.Icc a b, f α = chNH_aux_evZ (chRH_aux_numP k c.T) (20 * α) /
      ((chRH_aux_phi k c.T : ℝ) * chNH_aux_evZ (chRH_aux_denP k c.T) (20 * α)) :=
    fun α hα ↦ chRH_aux_profile_eq k c.T hv α (hD α hα) (hfac α hα)
  have hcont : ContinuousOn f (Set.Icc a b) := by
    have hg : ContinuousOn (fun α : ℝ ↦ chNH_aux_evZ (chRH_aux_numP k c.T) (20 * α) /
        ((chRH_aux_phi k c.T : ℝ) * chNH_aux_evZ (chRH_aux_denP k c.T) (20 * α)))
        (Set.Icc a b) := by
      refine ContinuousOn.div ?_ ?_ fun α hα ↦ ?_
      · exact ((chRH_aux_evZ_continuous _).comp (continuous_const.mul continuous_id)).continuousOn
      · exact (continuous_const.mul ((chRH_aux_evZ_continuous _).comp
          (continuous_const.mul continuous_id))).continuousOn
      · have hΦ : (0 : ℝ) < chRH_aux_phi k c.T := by exact_mod_cast hv.phi_pos
        exact (mul_pos hΦ (hD α hα)).ne'
    exact hg.congr heq
  -- the level `U` is reached at `m`
  have hmU : f m ≤ U := by
    have hmI : m ∈ Set.Icc a b := ⟨ham, hmb⟩
    have hR := chRH_aux_point_sound _ _ hpt
    rw [chRH_aux_evZ_R, ← hm] at hR
    rw [heq m hmI, hU]
    have hΦ : (0 : ℝ) < chRH_aux_phi k c.T := by exact_mod_cast hv.phi_pos
    have huD' : (0 : ℝ) < c.uD := by exact_mod_cast huD
    rw [div_le_div_iff₀ (mul_pos hΦ (hD m hmI)) huD']
    linarith
  have hmS : m ∈ heatScan := by
    rw [hscan]
    exact ⟨haS.trans ham, hmb.trans hbS⟩
  refine ⟨?_, fun α ⟨hαS, hαmin⟩ ↦ ?_⟩
  · obtain ⟨α₀, hα₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨m, ham, hmb⟩ hcont
    rw [isMinOn_iff] at hmin
    have h0U : f α₀ ≤ U := (hmin m ⟨ham, hmb⟩).trans hmU
    have hα₀S : α₀ ∈ heatScan := by
      rw [hscan]
      exact ⟨haS.trans hα₀.1, hα₀.2.trans hbS⟩
    refine ⟨α₀, ⟨lt_of_le_of_ne hα₀.1 ?_, lt_of_le_of_ne hα₀.2 ?_⟩, hα₀S, ?_⟩
    · rintro h0
      have := hout α₀ hα₀S (Or.inl h0.symm.le)
      linarith
    · rintro h0
      have := hout α₀ hα₀S (Or.inr h0.symm.le)
      linarith
    · rw [isMinOn_iff]
      intro α hα
      by_cases hin : α ∈ Set.Icc a b
      · exact hmin α hin
      · have : α ≤ a ∨ b ≤ α := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hin
          rcases hin with h1 | h1
          · exact Or.inl h1.le
          · exact Or.inr h1.le
        exact h0U.trans (hout α hα this).le
  · rw [isMinOn_iff] at hαmin
    have hαU : f α ≤ U := (hαmin m hmS).trans hmU
    refine ⟨lt_of_not_ge fun h1 ↦ ?_, lt_of_not_ge fun h1 ↦ ?_⟩
    · have := hout α hαS (Or.inl h1)
      linarith
    · have := hout α hαS (Or.inr h1)
      linarith

end IsingGalois
