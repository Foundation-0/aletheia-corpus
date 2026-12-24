/- Reading edition
Defines residue extraction and insertion maps on polynomials modulo q, splits polynomials
by residue class, and shows Frobenius pullbacks of graded families keep shift stability
and saturation for Frobenius-type exponents.
-/

module

public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {q : ℕ}

def extractResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  (basisMonomials K).constr K fun i => if i % q = r then X ^ (i / q) else 0
def insertResidue (K : Type) [Field K] (q r : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K (X ^ r) ∘ₗ (expand K q).toLinearMap

theorem insertResidue_apply (r : ℕ) (f : K[X]) : insertResidue K q r f = X ^ r * expand K q f := rfl

theorem extractResidue_X_pow (r i : ℕ) :
    extractResidue K q r (X ^ i) = if i % q = r then X ^ (i / q) else 0 := by
  have h : (X ^ i : K[X]) = basisMonomials K i := by
    simp [coe_basisMonomials, monomial_one_right_eq_X_pow]
  rw [h, extractResidue, Module.Basis.constr_basis]

theorem linearMap_ext_X_pow {S T : K[X] →ₗ[K] K[X]} (h : ∀ i, S (X ^ i) = T (X ^ i)) : S = T :=
  (basisMonomials K).ext fun i => by
    simpa [coe_basisMonomials, monomial_one_right_eq_X_pow] using h i

theorem eq_mul_add_iff_mod_div {r : ℕ} (hr : r < q) (i j : ℕ) :
    i = q * j + r ↔ i % q = r ∧ j = i / q := by
  rw [eq_comm (a := j), and_comm, Nat.div_mod_unique (by omega)]
  omega

theorem coeff_extractResidue {r : ℕ} (hr : r < q) (f : K[X]) (j : ℕ) :
    (extractResidue K q r f).coeff j = f.coeff (q * j + r) := by
  have key : (lcoeff K j).comp (extractResidue K q r) = lcoeff K (q * j + r) :=
    (basisMonomials K).ext fun i => by
      simp only [coe_basisMonomials, monomial_one_right_eq_X_pow, LinearMap.comp_apply,
        lcoeff_apply, extractResidue_X_pow]
      split_ifs with h <;> simp [coeff_X_pow, eq_comm (a := q * j + r), eq_mul_add_iff_mod_div hr, h]
  exact LinearMap.congr_fun key f

theorem residueMatrix_eq_coeffMatrix {r : ℕ} (hr : r < q) (e : ℕ) : representativeOrZero K q r e = coeffMatrix (extractResidue K q r) e _ := by
  funext j i
  show (if (i : ℕ) = q * j + r then 1 else 0) = (extractResidue K q r (X ^ (i : ℕ))).coeff j
  rw [coeff_extractResidue hr, coeff_X_pow]
  exact if_congr eq_comm rfl rfl

theorem lt_residue_count_iff2 {r : ℕ} (hr : r < q) (e j : ℕ) : j < (e + q - 1 - r) / q ↔ q * j + r < e := by
  have hq : 0 < q := by omega
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.one_mul, Nat.mul_comm j q]
  omega

theorem degree_extractResidue_lt {r : ℕ} (hr : r < q) {f : K[X]} {e e' : ℕ} (hf : f.degree < e)
    (h : ∀ j, q * j + r < e → j < e') : (extractResidue K q r f).degree < e' := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  exact fun m hm => (coeff_extractResidue hr f m).trans (hf _ (not_lt.1 fun h' => (h m h').not_ge hm))

theorem extractResidue_expand_mul (hq : 0 < q) (r : ℕ) (a f : K[X]) :
    extractResidue K q r (expand K q a * f) = a * extractResidue K q r f := by
  have key (k i : ℕ) : extractResidue K q r (expand K q (X ^ k) * X ^ i) = X ^ k * extractResidue K q r (X ^ i) := by
    rw [map_pow, expand_X, ← pow_mul, ← pow_add, extractResidue_X_pow, extractResidue_X_pow, Nat.mul_add_mod,
      Nat.mul_add_div hq]
    split_ifs <;> simp [pow_add]
  have h1 : ∀ i : ℕ, ∀ b, extractResidue K q r (expand K q b * X ^ i) = b * extractResidue K q r (X ^ i) :=
    fun i b => LinearMap.congr_fun (linearMap_ext_X_pow
      (S := extractResidue K q r ∘ₗ LinearMap.mulRight K (X ^ i) ∘ₗ (expand K q).toLinearMap)
      (T := LinearMap.mulRight K (extractResidue K q r (X ^ i)))
      fun k => by simpa [mul_comm] using key k i) b
  exact LinearMap.congr_fun (linearMap_ext_X_pow (S := extractResidue K q r ∘ₗ LinearMap.mulLeft K (expand K q a))
    (T := LinearMap.mulLeft K a ∘ₗ extractResidue K q r) fun i => by simpa using h1 i a) f

theorem sum_insert_extract_eq_id (hq : 0 < q) :
    ∑ r : Fin q, insertResidue K q r ∘ₗ extractResidue K q r = LinearMap.id := by
  refine linearMap_ext_X_pow fun i => ?_
  rw [LinearMap.sum_apply, Finset.sum_eq_single ⟨i % q, Nat.mod_lt i hq⟩]
  · rw [LinearMap.comp_apply, extractResidue_X_pow, ite_eq_left rfl, insertResidue_apply, map_pow, expand_X,
      ← pow_mul, ← pow_add, Nat.mod_add_div, LinearMap.id_apply]
  · exact fun b _ hb => by
      rw [LinearMap.comp_apply, extractResidue_X_pow, ite_eq_right fun h => hb (Fin.ext h.symm), map_zero]
  · simp

theorem mem_pull_iff {a : StructuralData M} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (a.pull q e).1 ↔ ∀ r : Fin q, act2 M.W (representativeOrZero K q r e) x ∈ (a _).1 := by
  change x ∈ (⨅ r : Fin q, (a _).comap2 (representativeOrZero K q r e)).1 ↔ _
  rw [← Finset.inf_univ_eq_iInf, SubmoduleModel.Sub.val_finset_inf, Finset.inf_univ_eq_iInf, Submodule.mem_iInf]
  exact forall_congr' fun r => SubmoduleModel.Sub.mem_comap2

theorem coeffMatrix_eq_sum_residues (hq : 0 < q) (T : K[X] →ₗ[K] K[X]) (e e' : ℕ) :
    coeffMatrix T e e' =
      ∑ r : Fin q, coeffMatrix (T ∘ₗ insertResidue K q r) ((e + q - 1 - r) / q) e' * representativeOrZero K q r e := by
  have hT : T = ∑ r : Fin q, (T ∘ₗ insertResidue K q r) ∘ₗ extractResidue K q r := by
    refine LinearMap.ext fun f => ?_
    simpa using (congrArg T (LinearMap.congr_fun (sum_insert_extract_eq_id (K := K) hq) f)).symm
  nth_rw 1 [hT]
  rw [coeff_matrix_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [residueMatrix_eq_coeffMatrix r.2, coeff_matrix_mul_eq_comp]
  exact fun i hi => degree_extractResidue_lt r.2 (degree_X_pow_lt hi) fun j hj => (lt_residue_count_iff2 r.2 e j).2 hj

theorem pull_map_le (hq : 0 < q) {a : StructuralData M} (T : K[X] →ₗ[K] K[X]) {e e' : ℕ}
    {B : M.Sub (Fin e')}
    (h : ∀ r < q, (a ((e + q - 1 - r) / q)).map (coeffMatrix (T ∘ₗ insertResidue K q r) _ e') ≤ B) :
    (a.pull q e).map (coeffMatrix T e e') ≤ B := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [coeffMatrix_eq_sum_residues hq, matrix_action_sum_left]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticAction_mul_apply]
  exact SubmoduleModel.Sub.le_iff_pointwise.1 (h r r.2) (SubmoduleModel.Sub.mem_map2.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩)

theorem le_pull_of_map_extractResidue_le {a : StructuralData M} {e : ℕ} {B : M.Sub (Fin e)}
    (h : ∀ r < q, B.map (coeffMatrix (extractResidue K q r) e _) ≤ a ((e + q - 1 - r) / q)) :
    B ≤ a.pull q e := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => mem_pull_iff.2 fun r => ?_
  rw [residueMatrix_eq_coeffMatrix r.2]
  exact SubmoduleModel.Sub.le_iff_pointwise.1 (h r r.2) (SubmoduleModel.Sub.mem_map2.2 ⟨x, hx, rfl⟩)

theorem pull_mono_at_degree {a b : StructuralData M} {e : ℕ} (h : ∀ r < q, a ((e + q - 1 - r) / q) ≤ b _) :
    a.pull q e ≤ b.pull q e :=
  iInf_mono fun r => SubmoduleModel.Sub.comap_mono2 _ (h r r.2)

private theorem pull_map_extractResidue_mul_le (hq : 0 < q) {a : StructuralData M} (h : a.IsShiftStable) (u : K[X]) {N e r m : ℕ}
    (hr : r < q) (hN : u.natDegree ≤ N) (hm : (e + N + q - 1 - r) / q ≤ m) :
    (a.pull q e).map (coeffMatrix (extractResidue K q r ∘ₗ LinearMap.mulLeft K u) e m) ≤ a m := by
  refine pull_map_le hq _ fun s hs => ?_
  have hT : (extractResidue K q r ∘ₗ LinearMap.mulLeft K u) ∘ₗ insertResidue K q s =
      LinearMap.mulLeft K (extractResidue K q r (u * X ^ s)) := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, insertResidue_apply]
    rw [show u * (X ^ s * expand K q f) = expand K q f * (u * X ^ s) by ring,
      extractResidue_expand_mul hq, mul_comm]
  rw [hT, ← mul_matrix_eq_coeff_matrix]
  by_cases hWitness : extractResidue K q r (u * X ^ s) = 0
  · rw [hWitness, show multMatrix (0 : K[X]) _ _ = 0 by funext i j; simp [multMatrix], SubmoduleModel.Sub.map_zero2]
    exact bot_le
  refine map_mul_polynomial_le h (le_trans ?_ hm)
  have hc := leadingCoeff_ne_zero.2 hWitness
  rw [← coeff_natDegree, coeff_extractResidue hr] at hc
  have h1 : q * (extractResidue K q r (u * X ^ s)).natDegree + r ≤ N + s := by
    by_contra hlt
    exact hc <| coeff_eq_zero_of_natDegree_lt <|
      (natDegree_mul_le.trans (Nat.add_le_add hN (natDegree_X_pow_le s))).trans_lt (by omega)
  have h2 := Nat.div_mul_le_self (e + q - 1 - s) q
  rw [Nat.le_div_iff_mul_le hq, Nat.add_mul, Nat.mul_comm (extractResidue K q r (u * X ^ s)).natDegree]
  omega

theorem map_multMatrix_pull_le (hq : 0 < q) {a : StructuralData M} (h : a.IsShiftStable) {u : K[X]} {e e' : ℕ}
    (he : e + u.natDegree ≤ e') : (a.pull q e).map (multMatrix u e e') ≤ a.pull q e' := by
  refine le_pull_of_map_extractResidue_le fun r hr => ?_
  rw [mul_matrix_eq_coeff_matrix, map_coeff_matrix_comp _ _ _ fun i hi => by
    rw [LinearMap.mulLeft_apply]; exact degree_mul_lt_of_natDegree_le le_rfl (degree_X_pow_lt hi) he]
  exact pull_map_extractResidue_mul_le hq h u hr le_rfl (Nat.div_le_div_right (by omega))

def IsFrobeniusExponent (K : Type) [Field K] (q : ℕ) : Prop :=
  0 < q ∧ ∀ α β : K, (C α * X + C β) ^ q = expand K q (C (α ^ q) * X + C (β ^ q))

theorem is_saturated_pull (hq : IsFrobeniusExponent K q) {a : StructuralData M} (h : a.IsSaturated2) (hm : a.IsShiftStable) : (a.pull q).IsSaturated2 := by
  intro α β e hαβ
  have hqFirst := hq.1
  have hDegLt : ∀ i < e, (LinearMap.mulLeft K (C α * X + C β) (X ^ i)).degree < (e + 1 : ℕ) :=
    fun i hi => by
      rw [LinearMap.mulLeft_apply]; exact degree_mul_lt_of_natDegree_le natDegree_linear_le (degree_X_pow_lt hi) le_rfl
  refine le_antisymm ?_ ?_
  · refine le_pull_of_map_extractResidue_le fun r hr => ?_
    have hPowNeZero : (α ^ q, β ^ q) ≠ 0 := by simpa [hqFirst.ne'] using hαβ
    rw [← h (α ^ q) (β ^ q) _ hPowNeZero, ← SubmoduleModel.Sub.map_le_iff_le_comap2, shiftMatrix_eq_multMatrix, mul_matrix_eq_coeff_matrix,
      map_coeff_matrix_comp _ _ _ fun i hi =>
        degree_extractResidue_lt hr (degree_X_pow_lt hi) fun j hj => (lt_residue_count_iff2 hr e j).2 hj]
    have hCompEq : LinearMap.mulLeft K (C (α ^ q) * X + C (β ^ q)) ∘ₗ extractResidue K q r =
        (extractResidue K q r ∘ₗ LinearMap.mulLeft K ((C α * X + C β) ^ (q - 1))) ∘ₗ
          LinearMap.mulLeft K (C α * X + C β) := by
      refine LinearMap.ext fun f => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hqFirst, hq.2, extractResidue_expand_mul hqFirst]
    rw [hCompEq, ← map_coeff_matrix_comp _ _ _ hDegLt, ← mul_matrix_eq_coeff_matrix, ← shiftMatrix_eq_multMatrix]
    refine le_trans (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap2.2 le_rfl))
      (pull_map_extractResidue_mul_le hqFirst hm _ hr ((natDegree_pow_le_of_le _ natDegree_linear_le).trans_eq
        (Nat.mul_one _)) ?_)
    rw [show e + 1 + (q - 1) + q - 1 - r = (e + q - 1 - r) + q by omega, Nat.add_div_right _ hqFirst]
  · rw [← SubmoduleModel.Sub.map_le_iff_le_comap2, shiftMatrix_eq_multMatrix]
    exact map_multMatrix_pull_le hqFirst hm (by have := natDegree_linear_le (a := α) (b := β); omega)

private theorem eval_row_eq_sum_residue_classes (hq : 0 < q) (p : K × K) (e : ℕ) :
    evalRow p e = ∑ r : Fin q, (p.1 ^ (r : ℕ) * p.2 ^ (e - 1 - r - q * ((e + q - 1 - r) / q - 1))) •
      (evalRow (p.1 ^ q, p.2 ^ q) ((e + q - 1 - r) / q) * representativeOrZero K q r e) := by
  funext u i
  have hr : (i : ℕ) % q < q := Nat.mod_lt _ hq
  rw [Matrix.sum_apply, Finset.sum_eq_single ⟨(i : ℕ) % q, hr⟩]
  · have hd := Nat.div_add_mod (i : ℕ) q
    have hi := i.isLt
    have hj : (i : ℕ) / q < (e + q - 1 - (i : ℕ) % q) / q := (lt_residue_count_iff2 hr e _).2 (by omega)
    have hn := (lt_residue_count_iff2 hr e ((e + q - 1 - (i : ℕ) % q) / q - 1)).1
      (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
    have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
    have hDivMod : (i : ℕ) % q + q * ((i : ℕ) / q) = i := by omega
    have E2 : e - 1 - (i : ℕ) % q - q * ((e + q - 1 - (i : ℕ) % q) / q - 1) +
        q * ((e + q - 1 - (i : ℕ) % q) / q - 1 - (i : ℕ) / q) = e - 1 - i := by
      rw [mul_tsub q ((e + q - 1 - (i : ℕ) % q) / q - 1) ((i : ℕ) / q)]
      omega
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨(i : ℕ) / q, hj⟩]
    · simp only [evalRow, representativeOrZero, smul_eq_mul]
      rw [ite_eq_left (by omega), mul_one, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add,
        ← pow_add, hDivMod, E2]
    · refine fun j _ hj' => ?_
      simp only [representativeOrZero]
      rw [ite_eq_right fun h' => hj' (Fin.ext ((eq_mul_add_iff_mod_div hr _ _).1 h').2), mul_zero]
    · simp
  · refine fun r _ hr' => ?_
    rw [Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    simp only [representativeOrZero]
    rw [ite_eq_right fun h' => hr' (Fin.ext ((eq_mul_add_iff_mod_div r.2 _ _).1 h').1.symm), mul_zero]
  · simp

theorem map_evalRow_pull_le (hq : 0 < q) {a : StructuralData M} (p : K × K) (e : ℕ) {S : M.Sub Unit}
    (h : ∀ n, (a n).map (evalRow (p.1 ^ q, p.2 ^ q) n) ≤ S) : (a.pull q e).map (evalRow p e) ≤ S := by
  refine SubmoduleModel.Sub.le_iff_pointwise.2 fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [eval_row_eq_sum_residue_classes hq, matrix_action_sum_left]
  refine Submodule.sum_mem _ fun r _ => ?_
  rw [arithmeticAction_smul_apply, arithmeticAction_mul_apply]
  exact Submodule.smul_mem _ _ (SubmoduleModel.Sub.le_iff_pointwise.1 (h _) (SubmoduleModel.Sub.mem_map2.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩))

theorem transformedFamily_eq_pull (hq : 0 < q) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) (hl : linearForm g' 0 ^ q = expand K q (linearForm g 0)) {A : ℕ → M.Sub Unit}
    (hA : Monotone A) (e : ℕ) :
    transformedFamily g' (fun j => A (j / q)) e = StructuralData.pull q (transformedFamily g A) e := by
  refine le_antisymm (le_pull_of_map_extractResidue_le fun r hr => ?_) ?_
  · refine map_transformed_family_le_of_factor g' hg _ (fun i => i / q) (fun i s h => hA h) fun i hi => ?_
    have hd := Nat.div_add_mod i q
    refine ⟨extractResidue K q r (linearForm g' 0 ^ (i % q) * linearForm g' 1 ^ (e - 1 - i)), ?_, ?_⟩
    · refine degree_extractResidue_lt hr (e := e - q * (i / q))
        (degree_mul_lt_of_natDegree_le (natDegree_linear_form_pow_le g' 0 _) (degree_second_form_pow_lt g' hi) ?_) fun j hj => ?_
      · omega
      · have := (lt_residue_count_iff2 hr e (j + i / q)).2 (by rw [Nat.mul_add]; omega)
        omega
    · rw [← extractResidue_expand_mul hq, map_pow, ← hl, ← pow_mul, ← mul_assoc, ← pow_add, hd, transformedMonomial]
  · refine SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
    suffices act2 M.W (coeffMatrix LinearMap.id e e) x ∈ (transformedFamily g' (fun j => A (j / q)) e).1 by
      rwa [coeff_matrix_id (K := K), arithmeticAction_one_apply] at this
    rw [coeffMatrix_eq_sum_residues hq, matrix_action_sum_left]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [arithmeticAction_mul_apply, LinearMap.id_comp]
    refine SubmoduleModel.Sub.le_iff_pointwise.1 (map_transformed_family_le_of_factor g hg' _ (fun j => q * j) (fun j s h => hA ?_)
      fun j hj => ?_) (SubmoduleModel.Sub.mem_map2.2 ⟨_, mem_pull_iff.1 hx r, rfl⟩)
    · exact (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h)
    · have hn := (lt_residue_count_iff2 r.2 e ((e + q - 1 - r) / q - 1)).1
        (Nat.sub_lt (Nat.zero_lt_of_lt hj) Nat.one_pos)
      have hle := Nat.mul_le_mul_left q (Nat.le_sub_one_of_lt hj)
      have hMulLe := Nat.mul_le_mul_right q (natDegree_linear_form_pow_le g 1 ((e + q - 1 - r) / q - 1 - j))
      refine ⟨X ^ (r : ℕ) * expand K q (linearForm g 1 ^ ((e + q - 1 - r) / q - 1 - j)), ?_, ?_⟩
      · refine degree_mul_lt_of_natDegree_le (natDegree_X_pow_le _) (e := q * ((e + q - 1 - r) / q - 1 - j) + 1)
          (degree_lt_of_natDegree_lt ?_) ?_
        · rw [natDegree_expand, Nat.mul_comm q]
          omega
        · rw [mul_tsub]
          omega
      · rw [insertResidue_apply, transformedMonomial, map_mul, map_pow (expand K q) (linearForm g 0), ← hl, ← pow_mul]
        ring

end PolynomialAction
end LocalModels
end AuxiliaryTheory
