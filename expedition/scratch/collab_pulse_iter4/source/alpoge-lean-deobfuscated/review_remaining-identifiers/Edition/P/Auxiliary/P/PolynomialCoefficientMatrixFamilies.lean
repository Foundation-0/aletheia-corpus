/- Reading edition
Represents polynomial linear maps by coefficient matrices, builds families transformed by
binary linear forms through symmetric powers, and shows shift-stable graded families are
preserved by polynomial multiplication matrices.
-/

module

public import P.Auxiliary.G.GradedSubspaceFamiliesSaturationPart2

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem degree_lt_of_natDegree_lt {f : K[X]} {e : ℕ} (h : f.natDegree < e) : f.degree < e :=
  degree_le_natDegree.trans_lt (by exact_mod_cast h)

theorem degree_lt_of_nonzero_natDegree_lt {f : K[X]} {e : ℕ} (h : f ≠ 0 → f.natDegree < e) : f.degree < e := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · exact degree_lt_of_natDegree_lt (h hf)

theorem degree_mul_lt_of_natDegree_le {u f : K[X]} {e m e' : ℕ} (hu : u.natDegree ≤ m) (hf : f.degree < e)
    (h : e + m ≤ e') :
    (u * f).degree < e' := by
  refine degree_lt_of_nonzero_natDegree_lt fun h0 => ?_
  have := (natDegree_lt_iff_degree_lt (right_ne_zero_of_mul h0)).2 hf
  have := natDegree_mul_le (p := u) (q := f)
  omega

theorem degree_X_pow_lt {i e : ℕ} (h : i < e) : (X ^ i : K[X]).degree < e :=
  degree_lt_of_natDegree_lt (by rw [natDegree_X_pow]; exact h)

theorem natDegree_linear_form_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (linearForm g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem natDegree_linear_form_pow_le (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) (n : ℕ) :
    (linearForm g i ^ n).natDegree ≤ n :=
  by simpa using natDegree_pow_le_of_le n (natDegree_linear_form_le_one g i)

def transformedMonomial (g : Matrix (Fin 2) (Fin 2) K) (e j : ℕ) : K[X] := linearForm g 0 ^ j * linearForm g 1 ^ (e - 1 - j)

theorem degree_second_form_pow_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) :
    (linearForm g 1 ^ (e - 1 - j)).degree < (e - j : ℕ) :=
  degree_lt_of_natDegree_lt ((natDegree_linear_form_pow_le g 1 _).trans_lt (by omega))

theorem degree_transformed_monomial_lt (g : Matrix (Fin 2) (Fin 2) K) {e j : ℕ} (h : j < e) : (transformedMonomial g e j).degree < e :=
  degree_mul_lt_of_natDegree_le (natDegree_linear_form_pow_le g 0 j) (degree_second_form_pow_lt g h) (by omega)

theorem exists_transformed_monomial_expansion {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {e : ℕ} {f : K[X]}
    (hf : f.degree < e) :
    ∃ c : Fin e → K, f = ∑ j, c j • transformedMonomial g e j := by
  classical
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2
    ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)))
    fun i : Fin e => f.coeff i
  refine ⟨c, ext fun n => ?_⟩
  rw [finsetSum_coeff]
  simp only [coeff_smul, smul_eq_mul]
  by_cases hn : n < e
  · simp [← congrFun hc ⟨n, hn⟩, Matrix.mulVec, dotProduct, symPowMatrix, transformedMonomial, mul_comm]
  · have hn : (e : WithBot ℕ) ≤ n := by exact_mod_cast not_lt.1 hn
    simp [coeff_eq_zero_of_degree_lt (hf.trans_le hn),
      fun j : Fin e => coeff_eq_zero_of_degree_lt ((degree_transformed_monomial_lt g j.2).trans_le hn)]

def coeffSmulVector (e : ℕ) (f : K[X]) (w : M.W) : Fin e → M.W := fun r => f.coeff r • w
def coeffMatrix (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) K :=
  fun r i => (T (X ^ (i : ℕ))).coeff r

theorem coeff_vector_smul (e : ℕ) (c : K) (f : K[X]) (w : M.W) : coeffSmulVector e (c • f) w = c • coeffSmulVector e f w := by
  funext r
  simp [coeffSmulVector, mul_smul]

theorem coeff_vector_sum {J : Type*} (s : Finset J) (e : ℕ) (f : J → K[X]) (w : M.W) :
    coeffSmulVector e (∑ j ∈ s, f j) w = ∑ j ∈ s, coeffSmulVector e (f j) w := by
  funext r
  simp [coeffSmulVector, finsetSum_coeff, Finset.sum_smul]

theorem mul_matrix_eq_coeff_matrix (u : K[X]) (e e' : ℕ) : multMatrix u e e' = coeffMatrix (LinearMap.mulLeft K u) e e' := rfl

theorem sum_coeff_mul_eq_coeff_apply (T : K[X] →ₗ[K] K[X]) {e : ℕ} {f : K[X]} (hf : f.degree < e) (r : ℕ) :
    ∑ i : Fin e, (T (X ^ (i : ℕ))).coeff r * f.coeff i = (T f).coeff r := by
  by_cases h0 : f = 0
  · simp [h0]
  have hn := (natDegree_lt_iff_degree_lt h0).2 hf
  conv_rhs => rw [as_sum_range' f e hn]
  simp [finsetSum_coeff, Finset.sum_range, ← smul_X_eq_monomial, mul_comm]

theorem coeff_matrix_action_coeff_vector (T : K[X] →ₗ[K] K[X]) {e : ℕ} (e' : ℕ) {f : K[X]} (hf : f.degree < e)
    (w : M.W) :
    act2 M.W (coeffMatrix T e e') (coeffSmulVector e f w) = coeffSmulVector e' (T f) w := by
  funext r
  simp only [arithmeticAction_apply, coeffMatrix, coeffSmulVector, smul_smul, ← Finset.sum_smul, sum_coeff_mul_eq_coeff_apply T hf]

theorem coeff_matrix_mul_eq_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e') :
    coeffMatrix S e' e'' * coeffMatrix T e e' = coeffMatrix (S ∘ₗ T) e e'' := by
  ext r i
  simp only [Matrix.mul_apply, coeffMatrix, LinearMap.comp_apply]
  exact sum_coeff_mul_eq_coeff_apply S (h i i.2) r

theorem map_coeff_matrix_comp (S T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (e'' : ℕ)
    (h : ∀ i < e, (T (X ^ i)).degree < e')
    (A : M.Sub (Fin e)) :
    (A.map (coeffMatrix T e e')).map (coeffMatrix S e' e'') = A.map (coeffMatrix (S ∘ₗ T) e e'') := by
  rw [SubmoduleModel.Sub.map_map2, coeff_matrix_mul_eq_comp S T e'' h]

theorem map_mul_matrix_comp (u v : K[X]) {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e')
    (A : M.Sub (Fin e)) :
    (A.map (multMatrix u e e')).map (multMatrix v e' e'') = A.map (multMatrix (v * u) e e'') := by
  simp only [mul_matrix_eq_coeff_matrix]
  rw [map_coeff_matrix_comp _ _ e'' fun i hi => degree_mul_lt_of_natDegree_le le_rfl (degree_X_pow_lt hi) h]
  congr 2
  exact LinearMap.ext fun p => by simp

theorem coeff_matrix_id (e : ℕ) : coeffMatrix (LinearMap.id : K[X] →ₗ[K] K[X]) e e = 1 := by
  ext r i
  simp [coeffMatrix, Matrix.one_apply, coeff_X_pow, Fin.val_inj]

theorem coeff_matrix_sum {J : Type*} (s : Finset J) (T : J → K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    coeffMatrix (∑ j ∈ s, T j) e e' = ∑ j ∈ s, coeffMatrix (T j) e e' := by
  ext r i
  simp [coeffMatrix, Matrix.sum_apply, LinearMap.sum_apply, finsetSum_coeff]

theorem matrix_action_sum_left {ι κ J : Type} [Fintype ι] (s : Finset J) (t : J → Matrix κ ι K) (x : ι → M.W) :
    act2 M.W (∑ j ∈ s, t j) x = ∑ j ∈ s, act2 M.W (t j) x := by
  ext k
  simp only [arithmeticAction_apply, Finset.sum_apply, Matrix.sum_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem transformed_action_eq_sum (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) (x : Fin e → M.W) :
    act2 M.W (symPowMatrix g e) x = ∑ i : Fin e, coeffSmulVector e (transformedMonomial g e i) (x i) := by
  funext r
  rw [arithmeticAction_apply, Finset.sum_apply]
  rfl

def transformedFamily (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (e : ℕ) : M.Sub (Fin e) :=
  (productSub fun j : Fin e => A j).map (symPowMatrix g e)

theorem transformed_family_one (A : ℕ → M.Sub Unit) (e : ℕ) : transformedFamily 1 A e = productSub fun j : Fin e => A j := by
  simp only [transformedFamily, symPowMatrix_one, SubmoduleModel.Sub.map_one2]

theorem transformed_monomial_mem (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) {e j : ℕ} (hj : j < e)
    {w : M.W}
    (hw : (fun _ => w) ∈ (A j).1) : coeffSmulVector e (transformedMonomial g e j) w ∈ (transformedFamily g A e).1 := by
  classical
  rw [transformedFamily, SubmoduleModel.Sub.mem_map2]
  refine ⟨Pi.single (⟨j, hj⟩ : Fin e) w, (mem_sigmaTensor_iff _ _).2 fun i => ?_, ?_⟩
  · rcases eq_or_ne i ⟨j, hj⟩ with rfl | hi
    · simpa using hw
    · convert (A i).1.zero_mem using 1
      exact funext fun _ => by simp [Pi.single_eq_of_ne hi]
  · rw [transformed_action_eq_sum, Fintype.sum_eq_single (⟨j, hj⟩ : Fin e)]
    · simp
    exact fun i hi => funext fun r => by simp [coeffSmulVector, Pi.single_eq_of_ne hi]

theorem linear_form_pow_mul_mem {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit)
    {e i : ℕ} {w : M.W}
    (hw : ∀ r, i ≤ r → (fun _ => w) ∈ (A r).1) {f : K[X]} (hf : f.degree < (e - i : ℕ)) :
    coeffSmulVector e (linearForm g 0 ^ i * f) w ∈ (transformedFamily g A e).1 := by
  obtain ⟨c, rfl⟩ := exists_transformed_monomial_expansion hg hf
  rw [Finset.mul_sum, coeff_vector_sum]
  refine (transformedFamily g A e).1.sum_mem fun k _ => ?_
  have hk : i + k < e := by have := k.2; omega
  have hb : linearForm g 0 ^ i * (c k • transformedMonomial g (e - i) k) = c k • transformedMonomial g e (i + k) := by
    simp only [mul_smul_comm, transformedMonomial, ← mul_assoc, ← pow_add,
      show e - i - 1 - (k : ℕ) = e - 1 - (i + k) by omega]
  rw [hb, coeff_vector_smul]
  exact (transformedFamily g A e).1.smul_mem _ (transformed_monomial_mem g A hk (hw _ (Nat.le_add_right i k)))

theorem map_transformed_family_le (g : Matrix (Fin 2) (Fin 2) K) (A : ℕ → M.Sub Unit) (T : K[X] →ₗ[K] K[X])
    {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ i < e, ∀ w, (fun _ => w) ∈ (A i).1 → coeffSmulVector e' (T (transformedMonomial g e i)) w ∈ B.1) :
    (transformedFamily g A e).map (coeffMatrix T e e') ≤ B := by
  rw [transformedFamily, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, arithmeticAction_mul_apply, transformed_action_eq_sum, map_sum]
  refine B.1.sum_mem fun i _ => ?_
  rw [coeff_matrix_action_coeff_vector T e' (degree_transformed_monomial_lt g i.2)]
  exact h i i.2 _ ((mem_sigmaTensor_iff _ x).1 hx i)

theorem map_transformed_family_le_of_factor (g : Matrix (Fin 2) (Fin 2) K) {g' : Matrix (Fin 2) (Fin 2) K}
    (hg' : g'.det ≠ 0)
    {A A' : ℕ → M.Sub Unit} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ} (σ : ℕ → ℕ)
    (hA : ∀ i r, σ i ≤ r → A i ≤ A' r)
    (h : ∀ i < e, ∃ f : K[X], f.degree < (e' - σ i : ℕ) ∧ T (transformedMonomial g e i) = linearForm g' 0 ^ σ i * f) :
    (transformedFamily g A e).map (coeffMatrix T e e') ≤ transformedFamily g' A' e' := by
  refine map_transformed_family_le g A T fun i hi w hw => ?_
  obtain ⟨f, hf, hT⟩ := h i hi
  rw [hT]
  exact linear_form_pow_mul_mem hg' A' (fun r hr => SubmoduleModel.Sub.le_iff_pointwise.1 (hA i r hr) hw) hf

private theorem multMatrix_one (e : ℕ) : multMatrix (1 : K[X]) e e = 1 := by
  rw [mul_matrix_eq_coeff_matrix, LinearMap.mulLeft_one, coeff_matrix_id]

private theorem map_multMatrix_pow_le {a : StructuralData M} {v : K[X]} (hWitness : v.natDegree ≤ 1)
    (h : ∀ n, (a n).map (multMatrix v n (n + 1)) ≤ a (n + 1)) (e d : ℕ) :
    (a e).map (multMatrix (v ^ d) e (e + d)) ≤ a (e + d) := by
  induction d with
  | zero => rw [pow_zero, add_zero, multMatrix_one, SubmoduleModel.Sub.map_one2]
  | succ d ih =>
    have := natDegree_pow_le_of_le d hWitness
    rw [pow_succ', ← map_mul_matrix_comp (e' := e + d) _ _ _ (by omega)]
    exact (SubmoduleModel.Sub.map_mono2 _ ih).trans (h _)

theorem map_mul_one_le {a : StructuralData M} (h : a.IsShiftStable) {e e' : ℕ} (he : e ≤ e') :
    (a e).map (multMatrix 1 e e') ≤ a e' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  simpa using map_multMatrix_pow_le (v := 1) (by simp) (fun n => by simpa [shiftMatrix_eq_multMatrix] using h 0 1 n) e d

theorem map_mul_X_pow_le {a : StructuralData M} (h : a.IsShiftStable) (i : ℕ) {e e' : ℕ} (he : e + i ≤ e') :
    (a e).map (multMatrix (X ^ i) e e') ≤ a e' := by
  rw [← one_mul (X ^ i : K[X]), ← map_mul_matrix_comp (e' := e + i) _ _ _ (by simp)]
  exact (SubmoduleModel.Sub.map_mono2 _ (map_multMatrix_pow_le natDegree_X_le
    (fun n => by simpa [shiftMatrix_eq_multMatrix] using h 1 0 n) e i)).trans (map_mul_one_le h he)

theorem map_mul_polynomial_le {a : StructuralData M} (h : a.IsShiftStable) {u : K[X]} {e e' : ℕ} (he : e + u.natDegree ≤ e') :
    (a e).map (multMatrix u e e') ≤ a e' := by
  have hMultMatrixExpansion : multMatrix u e e' =
      ∑ k ∈ Finset.range (u.natDegree + 1), u.coeff k • multMatrix (X ^ k) e e' := by
    ext r i
    simp only [multMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [u.as_sum_range_C_mul_X_pow]
    simp only [Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul]
  rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, hMultMatrixExpansion, matrix_action_sum_left]
  refine (a e').1.sum_mem fun k hk => ?_
  rw [arithmeticAction_smul_apply]
  refine (a e').1.smul_mem _
    (SubmoduleModel.Sub.le_iff_pointwise.1 (map_mul_X_pow_le h k ?_) (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩))
  have := Finset.mem_range.1 hk
  omega

end PolynomialAction
end LocalModels
end AuxiliaryTheory
