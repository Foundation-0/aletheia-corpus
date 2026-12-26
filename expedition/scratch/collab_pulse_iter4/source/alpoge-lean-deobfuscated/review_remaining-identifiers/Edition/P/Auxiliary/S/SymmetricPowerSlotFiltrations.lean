/- Reading edition
Proves that matrices preserve tensor powers of subspaces, bounds dimensions of graded
families under shift relations, and defines polynomial slot families with degree bounds,
membership criteria, and dimension estimates via multiplication matrices.
-/

module
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData
public import P.Auxiliary.B.BlockProductsAndDimension
public import P.Auxiliary.P.PolynomialCoefficientMatrixFamilies

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
namespace Filtration11
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem arithmeticAction_mem_const_sigmaTensor (t : Matrix κ ι K) {S : M.Sub Unit} {x : ι → M.W} (hx : x ∈ (productSub fun _ : ι => S).1) :
    act2 M.W t x ∈ (productSub fun _ : κ => S).1 := by
  refine (mem_sigmaTensor_iff _ _).2 fun j => ?_
  rw [show (fun _ : Unit => act2 M.W t x j) = ∑ i, t j i • fun _ : Unit => x i by
    funext; simp [arithmeticAction_apply, Finset.sum_apply]]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((mem_sigmaTensor_iff _ _).1 hx i)

theorem mem_const_sigmaTensor_of_action_mem [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) {S : M.Sub Unit} {x : ι → M.W}
    (hx : act2 M.W t x ∈ (productSub fun _ : ι => S).1) : x ∈ (productSub fun _ : ι => S).1 := by
  have h := arithmeticAction_mem_const_sigmaTensor t⁻¹ hx
  rwa [arithmeticAction_comp_apply, Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht), arithmeticAction_one_apply] at h

theorem dim_map_le (t : Matrix κ ι K) (A : M.Sub ι) : size2 (M := M) (A.map t) ≤ size2 A := by
  linarith [dim_eq_map_add_ker t A, dim_nonneg (A ⊓ SubmoduleModel.Sub.comap2 t ⊥)]

theorem dim_le_of_map_le_sup (t : Matrix κ ι K) {A : M.Sub ι} {B Z : M.Sub κ} (h : A.map t ≤ B ⊔ Z) :
    size2 A ≤ size2 (M := M) (A ⊓ Z.comap2 t) + size2 B := by
  have h₂ := dim_eq_map_add_ker t (A ⊓ Z.comap2 t)
  rw [SubmoduleModel.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (SubmoduleModel.Sub.comap_mono2 t bot_le)] at h₂
  linarith [dim_eq_map_add_ker t A, dim_sup_add_dim_inf (A.map t) Z, dim_sup_add_dim_inf B Z, dim_nonneg (B ⊓ Z),
    dim_mono (sup_le h le_sup_right : A.map t ⊔ Z ≤ B ⊔ Z)]

theorem transformedFamily_le_of_row_smul {g g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {c : K} (h : g 0 = c • g' 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) (e : ℕ) : PolynomialAction.transformedFamily g A e ≤ PolynomialAction.transformedFamily g' A e := by
  have hl : linearForm g 0 = C c * linearForm g' 0 := by
    simp only [linearForm, congrFun h 0, congrFun h 1, Pi.smul_apply, smul_eq_mul, C_mul]; ring
  have hm := PolynomialAction.map_transformed_family_le_of_factor g hg' (A := A) (A' := A) LinearMap.id (e := e) (e' := e) id
    (fun i r hir => hA hir) fun i hi => ⟨C c ^ i * linearForm g 1 ^ (e - 1 - i), PolynomialAction.degree_lt_of_natDegree_lt ?_, ?_⟩
  · rwa [PolynomialAction.coeff_matrix_id, SubmoduleModel.Sub.map_one2] at hm
  · refine (natDegree_mul_le.trans ?_).trans_lt (show e - 1 - i < e - id i by simp; omega)
    rw [← C_pow, natDegree_C, zero_add]
    exact PolynomialAction.natDegree_linear_form_pow_le g 1 _
  · rw [LinearMap.id_apply, PolynomialAction.transformedMonomial, hl, mul_pow, id]; ring

theorem dim_le_sum_eval {a : StructuralData M} {p : K × K} (hp : p ≠ 0)
    (h : ∀ e, (a (e + 1)).comap2 (shiftMatrix p.2 (-p.1) e) ≤ a e) (e : ℕ) :
    size2 (a e) ≤ ∑ r ∈ Finset.range e, size2 (M := M) ((a (r + 1)).map (evalRow p (r + 1))) := by
  induction e with
  | zero => simp [show a 0 = ⊥ from Subtype.ext Submodule.eq_bot_of_subsingleton, dim_bot]
  | succ e ih =>
    have hk : a (e + 1) ⊓ comap2 (evalRow p (e + 1)) ⊥ =
        (comap2 (shiftMatrix p.2 (-p.1) e) (a (e + 1))).map (shiftMatrix p.2 (-p.1) e) := by
      rw [comap_evalRow_bot_eq_map_shiftMatrix hp, inf_comm, ← SubmoduleModel.Sub.map_inf_comap, top_inf_eq]
    have h₁ := dim_eq_map_add_ker (evalRow p (e + 1)) (a (e + 1))
    rw [hk] at h₁
    rw [Finset.sum_range_succ]
    linarith [dim_map_le (shiftMatrix p.2 (-p.1) e) (comap2 (shiftMatrix p.2 (-p.1) e) (a (e + 1))),
      dim_mono (h e)]

theorem eval_row_mul_mult_matrix (s : K) {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') :
    evalRow (s, 1) e' * multMatrix q e e' = q.eval s • evalRow (s, 1) e := by
  ext u i
  have hd : (q * X ^ (i : ℕ)).natDegree < e' :=
    (natDegree_mul_le.trans (by rw [natDegree_X_pow])).trans_lt (by omega)
  have hs : ∑ r : Fin e', s ^ (r : ℕ) * (q * X ^ (i : ℕ)).coeff r = (q * X ^ (i : ℕ)).eval s := by
    simp [eval_eq_sum_range' hd, ← Fin.sum_univ_eq_sum_range, mul_comm]
  simp only [Matrix.mul_apply, evalRow, multMatrix, one_pow, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [hs, eval_mul, eval_pow, eval_X]

variable {k : ℕ} (D : Data2 M k)

def slotPolynomial (i : ℕ) : K[X] := ∏ v, linearForm (D.g v) 0 ^ i

theorem natDegree_prod_linearForm_pow_le (s : Finset (Fin k)) (i : ℕ) : (∏ v ∈ s, linearForm (D.g v) 0 ^ i).natDegree ≤ s.card * i := by
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul _ _ _ fun v _ => PolynomialAction.natDegree_linear_form_pow_le (D.g v) 0 i

theorem natDegree_slotPolynomial_le (i : ℕ) : (slotPolynomial D i).natDegree ≤ k * i := by
  simpa [slotPolynomial] using natDegree_prod_linearForm_pow_le D Finset.univ i

def slotDegree (S : M.Sub Unit) (i : ℕ) : StructuralData M := fun e =>
  (D.sectionSubmodule (k * i + e) ⊓ productSub fun _ => S).comap2 (multMatrix (slotPolynomial D i) e (k * i + e))

theorem mem_slotDegree_of_mem_transformed {S : M.Sub Unit} {i e : ℕ} {x : Fin e → M.W} (hS : x ∈ (productSub fun _ => S).1)
    (hx : ∀ v, x ∈ (PolynomialAction.transformedFamily (D.g v) (fun r => (D.z v).step (D.R v - (i + r : ℕ))) e).1) : x ∈ (slotDegree D S i e).1 := by
  refine Submodule.mem_inf.2 ⟨?_, arithmeticAction_mem_const_sigmaTensor _ hS⟩
  rw [Data2.sectionSubmodule, ← Finset.inf_univ_eq_iInf, SubmoduleModel.Sub.val_finset_inf, Finset.inf_univ_eq_iInf,
    Submodule.mem_iInf]
  intro v
  have hle := PolynomialAction.map_transformed_family_le_of_factor (D.g v) (D.det v)
    (A := fun r => (D.z v).step (D.R v - (i + r : ℕ)))
    (A' := fun j : ℕ => (D.z v).step (D.R v - j))
    (LinearMap.mulLeft K (slotPolynomial D i)) (e := e) (e' := k * i + e) (fun r => i + r)
    (fun r j hj => (D.z v).anti (by gcongr))
    fun r hr => ⟨(∏ w ∈ Finset.univ.erase v, linearForm (D.g w) 0 ^ i) * linearForm (D.g v) 1 ^ (e - 1 - r),
      PolynomialAction.degree_lt_of_natDegree_lt ?_, ?_⟩
  · exact hle ⟨x, hx v, rfl⟩
  · refine (natDegree_mul_le.trans (add_le_add (natDegree_prod_linearForm_pow_le D _ i)
      (PolynomialAction.natDegree_linear_form_pow_le (D.g v) 1 _))).trans_lt ?_
    have := Nat.le_mul_of_pos_left i v.pos
    simp [Nat.sub_one_mul]
    omega
  · rw [LinearMap.mulLeft_apply, slotPolynomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), PolynomialAction.transformedMonomial,
      pow_add]; ring

private theorem multMatrix_mul_multMatrix {u v : K[X]} {e e' : ℕ} (e'' : ℕ) (h : e + u.natDegree ≤ e') :
    multMatrix v e' e'' * multMatrix u e e' = multMatrix (v * u) e e'' := by
  rw [PolynomialAction.mul_matrix_eq_coeff_matrix, PolynomialAction.mul_matrix_eq_coeff_matrix, PolynomialAction.mul_matrix_eq_coeff_matrix,
    PolynomialAction.coeff_matrix_mul_eq_comp _ _ _ fun i hi => PolynomialAction.degree_mul_lt_of_natDegree_le le_rfl (PolynomialAction.degree_X_pow_lt hi) h, LinearMap.mulLeft_mul]

variable [Infinite K]

theorem exists_eval_ne_zero : ∃ s : K, ∀ v, (linearForm (D.g v) 0).eval s ≠ 0 := by
  have hProdNeZero : ∏ v, linearForm (D.g v) 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ hWitness => D.det v (by
    have h₀ := congrArg (coeff · 0) hWitness
    have h₁ := congrArg (coeff · 1) hWitness
    simp [linearForm] at h₀ h₁
    simp [Matrix.det_fin_two, h₀, h₁])
  by_contra! h
  exact hProdNeZero (Polynomial.funext fun s => by simpa [eval_prod, Finset.prod_eq_zero_iff] using h s)

theorem dim_slotDegree_le_sum_eval (S : M.Sub Unit) (i : ℕ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    size2 (slotDegree D S i e) ≤ ∑ r ∈ Finset.range e, size2 (M := M) (S ⊓ (D.supportFiltration.eval2 p).step (D.degree2 - (k * i + r : ℕ))) := by
  obtain ⟨s, hs⟩ := exists_eval_ne_zero D
  have hq : ((s, 1) : K × K) ≠ 0 := by simp
  have hP : (slotPolynomial D i).eval s ≠ 0 := by simp [slotPolynomial, eval_prod, Finset.prod_eq_zero_iff, pow_eq_zero_iff', hs]
  have hoff : D.IsAdapted (-s, -1) := ⟨by simp,
    fun v hWitness => hs v (by
      simp only [Data2.ratio_scalar_descends] at hWitness
      simp [linearForm]
      linear_combination -hWitness)⟩
  have hSlotStepLe : ∀ e, (slotDegree D S i (e + 1)).comap2 (shiftMatrix 1 (-s) e) ≤ slotDegree D S i e := fun e => by
    have hc : multMatrix (slotPolynomial D i) (e + 1) (k * i + e + 1) * shiftMatrix 1 (-s) e =
        shiftMatrix 1 (-s) (k * i + e) * multMatrix (slotPolynomial D i) e (k * i + e) := by
      rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix,
        multMatrix_mul_multMatrix _ (by linarith [natDegree_linear_le (a := (1 : K)) (b := -s)]),
        multMatrix_mul_multMatrix _ (by linarith [natDegree_slotPolynomial_le D i]), mul_comm (slotPolynomial D i)]
    rw [slotDegree, slotDegree, ← add_assoc, SubmoduleModel.Sub.comap_comap2, hc, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.comap_inf2,
      D.sections_comap_linear hoff,
      StructuralData.isSaturated_const S 1 (-s) (k * i + e) fun h => one_ne_zero (congrArg Prod.fst h)]
  refine (dim_le_sum_eval hq hSlotStepLe e).trans (Finset.sum_le_sum fun r _ => ?_)
  set n := k * i + (r + 1) with hn
  set b : SaturatedFamily M := (D.generatedFamily n).inf2 (SaturatedFamily.const S)
  have hSlotMapLeFiber : (slotDegree D S i (r + 1)).map (evalRow (s, 1) (r + 1)) ≤ b.eval2 (s, 1) := by
    refine le_trans ?_ (le_iSup (fun e => (b.b e).map (evalRow (s, 1) e)) n)
    rintro _ ⟨f, hf, rfl⟩
    rw [← inv_smul_smul₀ hP (act2 M.W (evalRow (s, 1) (r + 1)) f), ← arithmeticAction_smul_apply,
      ← eval_row_mul_mult_matrix s (by linarith [natDegree_slotPolynomial_le D i] : r + 1 + _ ≤ n), ← arithmeticAction_comp_apply]
    exact Submodule.smul_mem _ _ ⟨_, (inf_le_inf_right _ (D.sections_le_saturatedFamily le_rfl) : D.sectionSubmodule n ⊓ _ ≤ _) hf, rfl⟩
  have hFiberLeStep : b.eval2 p ≤ S ⊓ (D.supportFiltration.eval2 p).step (D.degree2 - (k * i + r : ℕ)) := by
    have hidx : D.stepIndex ((D.degree2 : ℝ) - ((k * i + r : ℕ) : ℝ)) = n := by
      rw [Data2.stepIndex, Int.ceil_sub_natCast, Int.ceil_natCast]
      omega
    rw [D.supportFiltration_eval_step, hidx, inf_comm]
    exact le_inf (SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_left) p)
      ((SaturatedFamily.eval_mono (SaturatedFamily.le_iff_pointwise.2 fun _ => inf_le_right) p).trans (SaturatedFamily.eval_const2 S p).le)
  calc _ ≤ size2 (b.eval2 (s, 1)) := dim_mono hSlotMapLeFiber
    _ = size2 (b.eval2 p) := by rw [SaturatedFamily.dim_eval_eq_growthRate b hq, SaturatedFamily.dim_eval_eq_growthRate b hp]
    _ ≤ _ := dim_mono hFiberLeStep

end Filtration11
end AuxiliaryTheory.LocalModels
