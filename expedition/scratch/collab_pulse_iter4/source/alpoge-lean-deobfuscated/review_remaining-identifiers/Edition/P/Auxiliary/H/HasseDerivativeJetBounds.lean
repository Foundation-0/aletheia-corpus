/- Reading edition
Uses scaled Hasse derivatives to bound section spaces and shift spans. Over an
infinite field with k ≥ 2, invertible g and adapted kernel vector, bounds the q-jet
at step β by the product of kernel-fiber steps at β − j(k − 2) for 0 ≤ j < q.
-/

module

public import P.Auxiliary.S.SupportFiltrationTransformations
public import P.Auxiliary.P.PolynomialCoefficientActionsAndSupport
import P.Auxiliary.F.FrobeniusTwistProductSections

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace PolynomialAction
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}

theorem hasseDeriv_succ_X_mul (j : ℕ) (f : K[X]) :
    hasseDeriv (j + 1) (X * f) = X * hasseDeriv (j + 1) f + hasseDeriv j f := by
  ext n
  rcases n with _ | n
  · simp [hasseDeriv_coeff]
  · rw [coeff_add, coeff_X_mul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, ← add_assoc, coeff_X_mul,
      Nat.choose_succ_succ' (n + 1 + j) j, show n + (j + 1) = n + 1 + j by ring, Nat.cast_add]
    ring

theorem hasseDeriv_succ_linear_mul (α β : K) (j : ℕ) (f : K[X]) : hasseDeriv (j + 1) ((C α * X + C β) * f) =
    (C α * X + C β) * hasseDeriv (j + 1) f + C α * hasseDeriv j f := by
  rw [add_mul, mul_assoc, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul, hasseDeriv_succ_X_mul,
    smul_eq_C_mul, smul_eq_C_mul]
  ring

theorem linear_pow_dvd_hasseDeriv (α β : K) (i j : ℕ) (f : K[X]) :
    (C α * X + C β) ^ i ∣ (C α * X + C β) ^ j * hasseDeriv j ((C α * X + C β) ^ i * f) := by
  induction i generalizing j with
  | zero => simp
  | succ i ih =>
    rcases j with _ | j
    · simp
    rw [pow_succ' _ i, mul_assoc, hasseDeriv_succ_linear_mul, mul_add]
    refine dvd_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_dvd_mul_left _ (ih (j + 1))
    · rw [pow_succ' _ j, mul_assoc, mul_left_comm _ (C α)]
      exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right (ih j) _)

def scaledHasseDeriv (D : Data2 M k) (v₀ : Fin k) (j : ℕ) : K[X] →ₗ[K] K[X] :=
  LinearMap.mulLeft K ((∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0) ^ j) ∘ₗ hasseDeriv j

theorem scaledHasseDeriv_apply (D : Data2 M k) (v₀ : Fin k) (j : ℕ) (f : K[X]) :
    scaledHasseDeriv D v₀ j f = (∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0) ^ j * hasseDeriv j f := rfl

theorem degree_scaledHasseDeriv_lt (D : Data2 M k) (hk : 2 ≤ k) (v₀ : Fin k) (j : ℕ) {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    (scaledHasseDeriv D v₀ j f).degree < (e + j * (k - 2) : ℕ) := degree_lt_of_nonzero_natDegree_lt fun hNonzero => by
  have h₀ : hasseDeriv j f ≠ 0 := right_ne_zero_of_mul hNonzero
  have h₁ : j ≤ f.natDegree := not_lt.1 fun h => h₀ (hasseDeriv_eq_zero_of_lt_natDegree f j h)
  have h₂ : f.natDegree < e := (natDegree_lt_iff_degree_lt (by rintro rfl; simp at h₀)).2 hf
  have h₃ : (∏ v ∈ Finset.univ.erase v₀, linearForm (D.g v) 0).natDegree ≤ k - 2 + 1 := by
    refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun v _ => natDegree_linear_form_le_one _ 0).trans ?_)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h₄ := natDegree_pow_le_of_le j h₃
  have h₅ := natDegree_hasseDeriv_le f j
  refine natDegree_mul_le.trans_lt ?_
  rw [mul_add] at h₄
  omega

section Normal
variable (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0)
include hk h₀

theorem productSections_map_le (j e : ℕ) :
    (D.sectionSpace e).map (coeffMatrix (scaledHasseDeriv D v₀ j) e (e + j * (k - 2))) ≤
        D.sectionSpace (e + j * (k - 2)) := by
  rw [productSections_eq_iInf, productSections_eq_iInf]
  refine le_iInf fun v => (SubmoduleModel.Sub.map_mono2 _ (iInf_le _ v)).trans (map_transformed_family_le_of_factor _ (D.det v) _ id
    (fun i r h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)) fun i hi => ?_)
  rcases eq_or_ne v v₀ with rfl | hvNe
  · refine ⟨scaledHasseDeriv D v j (linearForm (D.g v) 1 ^ (e - 1 - i)),
      (degree_scaledHasseDeriv_lt D hk v j (degree_second_form_pow_lt _ hi)).trans_le (Nat.cast_le.2 (by simp only [id]; omega)), ?_⟩
    rw [transformedMonomial, linearForm, h₀, C_0, zero_mul, zero_add, ← C_pow, id, ← smul_eq_C_mul,
        map_smul, smul_eq_C_mul, C_pow]
  · have ha : D.g v 0 0 ≠ 0 := fun h => D.pairwise_first_rows_independent hvNe (by rw [h, h₀, zero_mul, mul_zero])
    obtain ⟨f, hf⟩ : linearForm (D.g v) 0 ^ i ∣ scaledHasseDeriv D v₀ j (transformedMonomial (D.g v) e i) :=
      (linear_pow_dvd_hasseDeriv _ _ i j _).trans (mul_dvd_mul_right
        (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hvNe, Finset.mem_univ v⟩)) j) _)
    refine ⟨f, degree_lt_of_nonzero_natDegree_lt fun hNonzero => ?_, hf⟩
    have deg : (linearForm (D.g v) 0).natDegree = 1 := natDegree_linear ha
    have hl : linearForm (D.g v) 0 ^ i ≠ 0 := pow_ne_zero i (by rintro h; simp [h] at deg)
    have := (natDegree_lt_iff_degree_lt (hf ▸ mul_ne_zero hl hNonzero)).2 (degree_scaledHasseDeriv_lt D hk v₀ j
        (degree_transformed_monomial_lt (D.g v) hi))
    rw [hf, natDegree_mul hl hNonzero, natDegree_pow, deg] at this
    simp only [id]
    omega

theorem productSections_le_eval_product (hoff : D.IsAdapted (0, 1)) (e : ℕ) :
    D.sectionSpace e ≤ productSub fun j : Fin e => (D.sectionSpace (e + j * (k - 2))).map (evalRow (0, 1) _) := by
  intro x hx
  refine (mem_productSub_iff _ _).2 fun j => ?_
  have hc : (∏ v ∈ Finset.univ.erase v₀, D.g v 0 1) ^ (j : ℕ) ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun v _ => by simpa [Data2.formValue] using hoff.2 v)
  have hpos : 0 < e + j * (k - 2) := by have := j.2; omega
  refine (Submodule.smul_mem_iff _ hc).1 ⟨_, productSections_map_le D hk h₀ j e ⟨x, hx, rfl⟩, funext fun _ => ?_⟩
  rw [matrixAction_apply, Finset.sum_eq_single ⟨0, hpos⟩ (fun r _ h => ?_) (by simp), matrixAction_apply,
    Finset.sum_eq_single j (fun i _ h => ?_) (by simp)]
  · rw [coeffMatrix, scaledHasseDeriv_apply, mul_coeff_zero, hasseDeriv_coeff, coeff_zero_eq_eval_zero]
    simp [evalRow, eval_prod, linearForm]
  · simp [coeffMatrix, scaledHasseDeriv_apply, hasseDeriv_coeff, coeff_X_pow, Fin.val_inj, h.symm]
  · have : (r : ℕ) ≠ 0 := fun h' => h (Fin.ext h')
    simp [evalRow, this]
end Normal

theorem shiftSpan_le_transformed (D : Data2 M k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0)
    {A : ℕ → M.Sub Unit} (hA : Monotone A) {e e' : ℕ} (he : e ≤ e') (h : D.sectionSpace e ≤ productSub fun j : Fin e => A j) :
    D.shiftSpan e e' ≤ transformedFamily g A e' := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  refine iSup_le fun i => (SubmoduleModel.Sub.map_mono2 _ (h.trans_eq (transformed_family_one A e).symm)).trans ?_
  refine map_transformed_family_le_of_factor 1 hg (LinearMap.mulLeft K (X ^ (i : ℕ))) id (fun _ _ h => hA h) fun r hr =>
    ⟨((g 0 0)⁻¹ ^ r) • X ^ (i : ℕ), (degree_smul_le _ _).trans_lt (degree_X_pow_lt ?_), ?_⟩
  · have := i.2
    simp only [id]
    omega
  · have : (C (g 0 0) : K[X]) ^ r * C (g 0 0)⁻¹ ^ r = 1 := by rw [← mul_pow, ← C_mul, mul_inv_cancel₀ hc, C_1, one_pow]
    simp only [LinearMap.mulLeft_apply, transformedMonomial, linearForm, h₁, id, smul_eq_C_mul, C_pow]
    simp only [Matrix.one_apply_eq, C_1, one_mul, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, C_0,
      add_zero, one_ne_zero, zero_mul, zero_add, one_pow, mul_one, mul_pow]
    linear_combination (-X ^ r * X ^ (i : ℕ)) * this

theorem transformed_map_le {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (A : ℕ → M.Sub Unit) {q e : ℕ} (h : q ≤ e) :
    (transformedFamily g A e).map (truncInvSymPow g q e) ≤ productSub fun j : Fin q => A j := by
  have : truncInvSymPow g q e * symPowMatrix g e = trunc K q e :=
    Matrix.nonsing_inv_mul_cancel_right _ _ (det_symPowMatrix_ne_zero hg e).isUnit
  rw [transformedFamily, SubmoduleModel.Sub.map_map2, this]
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_productSub_iff _ _).2 fun j => ?_
  rw [matrixAction_apply, Finset.sum_eq_single (j.castLE h) (fun i _ h => ?_) (by simp)]
  · simpa [trunc] using (mem_productSub_iff _ _).1 hx (j.castLE h)
  · rw [trunc, ite_eq_right fun h' => h (Fin.ext h'.symm), zero_smul]

theorem stepIndex_totalRadius_sub (D : Data2 M k) {β : ℝ} (h : D.stepIndex β ≠ 0) (n : ℕ) : D.stepIndex (β - n) = D.stepIndex β + n := by
  simp only [Data2.stepIndex, Int.ceil_sub_natCast] at h ⊢
  omega

variable [Infinite K]
theorem jets_step_le_vertical (D : Data2 M k) (hk : 2 ≤ k) {v₀ : Fin k} (h₀ : D.g v₀ 0 0 = 0) (hoff : D.IsAdapted (0, 1))
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (h₁ : g 0 1 = 0) (β : ℝ) (q : ℕ) : (D.supportFiltration.step β).jets g q ≤
      productSub fun j : Fin q => (D.supportFiltration.eval2 (0, 1)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  have hc : g 0 0 ≠ 0 := fun h0 => hg (by simp [Matrix.det_fin_two, h0, h₁])
  have hKernelProp : D.IsAdapted (firstRowKernelVector g) :=
    ⟨by simp [firstRowKernelVector, hc], fun v => by simpa [Data2.formValue, firstRowKernelVector, h₁, hc] using hoff.2 v⟩
  refine (D.map_shiftSpan_eq_jets hg hKernelProp (D.stepIndex β) q q le_rfl).ge.trans ?_
  rcases eq_or_ne (D.stepIndex β) 0 with h | h
  · rw [h, SubmoduleModel.Sub.map_le_iff_le_comap2]
    refine iSup_le fun i => ?_
    rintro _ ⟨x, -, rfl⟩
    rw [Subsingleton.elim x 0, map_zero]
    exact zero_mem _
  have mono : Monotone fun j : ℕ => (D.sectionSpace (D.stepIndex β + j * (k - 2))).map (evalRow (0, 1) _) := fun i j h =>
    D.eval_sections_monotone hoff.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  refine (SubmoduleModel.Sub.map_mono2 _ (shiftSpan_le_transformed D hg h₁ mono (Nat.le_add_right _ q)
      (productSections_le_eval_product D hk h₀ hoff _))).trans
    ((transformed_map_le hg _ (Nat.le_add_left q _)).trans (productSub_mono fun j => ?_))
  rw [Data2.supportFiltration_eval_step, D.eval_generatedFamily_off_support _ hoff, ← stepIndex_totalRadius_sub D h,
      Nat.cast_mul, Nat.cast_sub hk, Nat.cast_ofNat]

theorem jets_step_le_kernel (D : Data2 M k) (hk : 2 ≤ k) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hoff : D.IsAdapted (firstRowKernelVector g)) (β : ℝ) (q : ℕ) : (D.supportFiltration.step β).jets g q ≤
      productSub fun j : Fin q => (D.supportFiltration.eval2 (firstRowKernelVector g)).step (β - (j : ℕ) * (k - 2 : ℝ)) := by
  let v₀ : Fin k := ⟨0, by omega⟩
  let γ : Matrix (Fin 2) (Fin 2) K := !![D.g v₀ 0 1, -g 0 1; -D.g v₀ 0 0, g 0 0]
  have row : ∀ (a : Matrix (Fin 2) (Fin 2) K) j, (a * γ) 0 j = a 0 0 * γ 0 j + a 0 1 * γ 1 j := fun a j => by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  have hγ : γ.det ≠ 0 := fun h => hoff.2 v₀ (by
    simp only [γ, Matrix.det_fin_two_of] at h
    simp only [Data2.formValue, firstRowKernelVector]
    linear_combination h)
  have pairwise_first_rows_independent : Pairwise fun v w => (D.g v * γ) 0 0 * (D.g w * γ) 0 1 ≠ (D.g v * γ) 0 1 * (D.g w * γ) 0 0 :=
    fun v w h e => D.pairwise_first_rows_independent h (mul_right_cancel₀ hγ (by
      simp only [row] at e
      rw [Matrix.det_fin_two]
      linear_combination e))
  let E : Data2 M k := ⟨fun v => D.g v * γ, fun v => by rw [Matrix.det_mul]; exact mul_ne_zero (D.det v) hγ,
      pairwise_first_rows_independent,
    D.z, D.R, D.int⟩
  have fib : E.supportFiltration.eval2 (0, 1) = D.supportFiltration.eval2 (firstRowKernelVector g) := by
    rw [support_genericFiber_changeCoordinates D E γ hγ (fun _ => rfl) rfl]
    simp [γ, firstRowKernelVector]
  have jets : (E.supportFiltration.step β).jets (g * γ) q = (D.supportFiltration.step β).jets g q := by
    rw [support_step_changeCoordinates D E (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) (fun _ => rfl) rfl]
    exact SaturatedFamily.jets_change_coordinates _ _ g q
  rw [← fib, ← jets]
  refine jets_step_le_vertical E hk (v₀ := v₀) ?_ ⟨by simp, fun v => ?_⟩
    (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ) ?_ β q
  · simp [E, row, γ, mul_comm]
  · simpa [E, row, γ, Data2.formValue, firstRowKernelVector] using hoff.2 v
  · simp [row, γ, mul_comm]

end PolynomialAction
end LocalModels
end AuxiliaryTheory
