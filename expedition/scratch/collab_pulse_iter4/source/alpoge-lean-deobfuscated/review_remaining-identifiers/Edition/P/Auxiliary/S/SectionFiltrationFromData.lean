/- Reading edition
Studies section families built from matrix and filtration data, computes dimensions of
shift spans, proves saturation and eventual fullness, and assembles the generated
saturated families into a filtration indexed by real steps.
-/

module
public import P.Auxiliary.S.SupportDataAndPolynomialFamiliesPart2
import P.Auxiliary.T.TransformedFamilyShiftStability
import P.Auxiliary.G.GradedShiftSpanSaturation

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

namespace Data2
variable {k : ℕ} (D : Data2 M k)

private theorem shifted_steps_monotone (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem sections_eq_iInf_node_spaces (e : ℕ) :
    D.sectionSubmodule e = ⨅ v, Determinant2.branchSpace (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem sections_eq_iInf_jet_comap (e : ℕ) : D.sectionSubmodule e = ⨅ v, (jetStepSpace (D.z v) (D.R v)).comap2 (truncInvSymPow (D.g v) (2 * D.R v) e) := by
  rw [sections_eq_iInf_node_spaces]
  refine iInf_congr fun v => Determinant2.eq_comap_truncInvSymPow (D.det v) (D.shifted_steps_monotone v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem sections_closed_under_mul : StructuralData.IsShiftStable D.sectionSubmodule := fun α β e =>
  le_iInf fun v => (SubmoduleModel.Sub.map_mono2 _ (iInf_le _ v)).trans (Determinant2.isShiftStable_symPowMap (D.det v) (D.shifted_steps_monotone v) α β e)

private theorem comap_shiftMatrix_sections_eq_of_ne {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.sectionSubmodule (e + 1)).comap2 (shiftMatrix α β e) = D.sectionSubmodule e := by
  rw [sections_eq_iInf_node_spaces, sections_eq_iInf_node_spaces, FiniteRankModel.comap_iInf2]
  exact iInf_congr fun v => Determinant2.comap_shiftMatrix_symPowMap (D.det v) (D.shifted_steps_monotone v) (h v) e

theorem sections_comap_linear {α β : K} (h : D.IsAdapted (β, -α)) (e : ℕ) : (D.sectionSubmodule (e + 1)).comap2 (shiftMatrix α β e) = D.sectionSubmodule e :=
  D.comap_shiftMatrix_sections_eq_of_ne (fun v h0 => h.2 v (by simp only [ratio_scalar_descends]; linear_combination h0)) e

private theorem sections_comap_point_linear {p : K × K} (hp : D.IsAdapted p) (e : ℕ) :
    (D.sectionSubmodule (e + 1)).comap2 (shiftMatrix p.2 (-p.1) e) = D.sectionSubmodule e :=
  D.comap_shiftMatrix_sections_eq_of_ne (fun v h0 => hp.2 v (by simp only [ratio_scalar_descends]; linear_combination -h0)) e

private theorem twice_totalRadius_eq_sum : 2 * D.degree2 = ∑ v, 2 * D.R v := by rw [degree2, Finset.mul_sum]

private theorem productPolynomial_natDegree_le : D.productPolynomial_mul.natDegree ≤ 2 * D.degree2 := by
  rw [twice_totalRadius_eq_sum]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)

private theorem comap_mul_product_bot (e : ℕ) : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (multMatrix D.productPolynomial_mul e (e + 2 * D.degree2)) ⊥ = ⊥ :=
  comap_multMatrix_bot (Truncation.linearFormProduct_ne_zero (fun v => 2 * D.R v) D.det) e _ D.productPolynomial_natDegree_le

private theorem joint_jet_map_exact (e : ℕ) :
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) (Truncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) (e + 2 * D.degree2)) ⊤ = ⊤ ∧
      SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (Truncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) (e + 2 * D.degree2)) ⊥ =
        SubmoduleModel.Sub.map (multMatrix D.productPolynomial_mul e (e + 2 * D.degree2)) ⊤ := by
  rw [twice_totalRadius_eq_sum]
  exact distinct_chart_jet_matrix D.g D.det D.pairwise_first_rows_independent _ e

private theorem sections_eq_joint_jet_comap (e : ℕ) : D.sectionSubmodule e = (Truncation.sigmaSub (fun v => 2 * D.R v) fun v =>
    jetStepSpace (D.z v) (D.R v)).comap2 (Truncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) e) := by
  rw [Truncation.comap_sigmaSub_stacked, sections_eq_iInf_jet_comap]

theorem range_mul_product_le_sections (e : ℕ) :
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) (multMatrix D.productPolynomial_mul e (e + 2 * D.degree2)) ⊤ ≤ D.sectionSubmodule (e + 2 * D.degree2) := by
  rw [← (D.joint_jet_map_exact e).2, sections_eq_joint_jet_comap]
  exact SubmoduleModel.Sub.comap_mono2 _ bot_le

private theorem comap_mul_product_sections_eq_top (e : ℕ) : (D.sectionSubmodule (e + 2 * D.degree2)).comap2 (multMatrix D.productPolynomial_mul e (e + 2 * D.degree2)) = ⊤ :=
  eq_top_iff.2 (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (D.range_mul_product_le_sections e))

private theorem eval_zero_length_eq_bot (p : K × K) (A : M.Sub (Fin 0)) : A.map (evalRow p 0) = ⊥ := by
  rw [SubmoduleModel.Sub.eq_of_isEmpty A ⊥, SubmoduleModel.Sub.map_bot2]

theorem dim_sections_shift (e : ℕ) :
    FiniteRankModel.size2 (D.sectionSubmodule (e + 2 * D.degree2)) = e * M.mass2 + ∑ v, ((D.z v).mean2 + D.R v * M.mass2) := by
  rw [Truncation.dim_eq_map_add_comap_of_exact (D.comap_mul_product_bot e) (D.joint_jet_map_exact e).2, comap_mul_product_sections_eq_top, FiniteRankModel.dim_top,
    sections_eq_joint_jet_comap, SubmoduleModel.Sub.map_comap_eq2, (D.joint_jet_map_exact e).1, top_inf_eq, Truncation.dim_sigmaSub, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [jetStepSpace, rank_sigmaTensor, (D.int v).state_comparison_of_same_subset]
  exact Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 ((D.z v).step (D.R v - i))) _

private theorem dimensionIncrement_eq_full {e : ℕ} (he : 2 * D.degree2 < e) : D.rho2 e = M.mass2 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.degree2 := ⟨e - 1 - 2 * D.degree2, by omega⟩
  rw [rho2, show n + 1 + 2 * D.degree2 - 1 = n + 2 * D.degree2 by omega, dim_sections_shift, dim_sections_shift]
  push_cast
  ring

theorem dim_eval_eq_dimensionIncrement {p : K × K} (hp : D.IsAdapted p) (e : ℕ) :
    FiniteRankModel.size2 (M := M) ((D.sectionSubmodule e).map (evalRow p e)) = D.rho2 e := by
  cases e with
  | zero => simp [eval_zero_length_eq_bot, rho2, FiniteRankModel.dim_bot]
  | succ e =>
    rw [rho2, LinearProducts.dim_eq_eval_add_comap_shift hp.1 (D.sectionSubmodule (e + 1)), D.sections_comap_point_linear hp e, Nat.add_sub_cancel]
    ring

theorem eval_sections_monotone {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.sectionSubmodule e).map (evalRow p e) :=
  LinearProducts.monotone_eval_image D.sections_closed_under_mul hp

theorem eval_sections_eq_top {p : K × K} (hp : D.IsAdapted p) {e : ℕ} (he : 2 * D.degree2 < e) : (D.sectionSubmodule e).map (evalRow p e) = ⊤ :=
  FiniteRankModel.eq_of_le_of_dim_le le_top (by simp [D.dim_eval_eq_dimensionIncrement hp, D.dimensionIncrement_eq_full he, FiniteRankModel.dim_top])

private theorem stepIndex_antitone : Antitone D.stepIndex := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem stepIndex_left_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.stepIndex s = D.stepIndex a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [stepIndex, h]⟩

private theorem twice_totalRadius_lt_low_index : 2 * D.degree2 < D.stepIndex (-D.degree2) := by
  simp only [stepIndex, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem high_stepIndex_eq_zero : D.stepIndex (D.degree2 + 1) = 0 := by
  simp [stepIndex]

theorem eval_steps_form_filtration (p : K × K) (hp : D.IsAdapted p) : IsFiltration fun a => (D.sectionSubmodule (D.stepIndex a)).map (evalRow p _) :=
  IsFiltration.of_left_const_of_bounded (fun _ _ h => D.eval_sections_monotone hp.1 (D.stepIndex_antitone h))
    (fun a => (D.stepIndex_left_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.degree2, D.eval_sections_eq_top hp D.twice_totalRadius_lt_low_index⟩ ⟨D.degree2 + 1, D.high_stepIndex_eq_zero ▸ eval_zero_length_eq_bot p _⟩
open Classical in
def eval2 (p : K × K) : M.F := if hp : D.IsAdapted p then (D.eval_steps_form_filtration p hp).toFiltration3 else 0
theorem eval_step_eq_map {p : K × K} (hp : D.IsAdapted p) (a : ℝ) : (D.eval2 p).step a = (D.sectionSubmodule (D.stepIndex a)).map (evalRow p _) := by
  simp [eval2, hp]

theorem shiftSpan_self (e : ℕ) : D.shiftSpan e e = D.sectionSubmodule e := Determinant2.shift_span_self _
theorem shiftSpan_le_sections {e e' : ℕ} (h : e ≤ e') : D.shiftSpan e e' ≤ D.sectionSubmodule e' :=
  Determinant2.shift_span_le_of_shift_stable D.sections_closed_under_mul h

private theorem eval_shiftSpan_eq_eval_sections {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.shiftSpan e e').map (evalRow p e') = (D.sectionSubmodule e).map (evalRow p e) := Determinant2.map_shift_span_eval_row hp h

private theorem productPolynomial_eval_ne_zero {p : K × K} (hp : D.IsAdapted p) : PolynomialAction2.val p (2 * D.degree2) D.productPolynomial_mul ≠ 0 := by
  have key : ∀ s : Finset (Fin k), PolynomialAction2.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, linearForm (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.ratio_scalar_descends v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [PolynomialAction2.val_eq_sum_coeff]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, PolynomialAction2.mem_and_val_mul p
        (PolynomialAction2.natDegree_linear_form_pow_le _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)), ih,
        PolynomialAction2.val_linearForm_pow]; rfl
  rw [twice_totalRadius_eq_sum, productPolynomial_mul, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem capped_index_le_shifted_length (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.degree2 + 1) ≤ e' + 2 * D.degree2 := by
  omega

private theorem eval_saturatedFamily_le_sections {p : K × K} (hp : D.IsAdapted p) (e e' : ℕ) :
    (D.shiftPreimageFamily e e').map (evalRow p e') ≤ (D.sectionSubmodule e).map (evalRow p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (eval_zero_length_eq_bot p _).trans_le bot_le
  dsimp only [shiftPreimageFamily]
  rw [← SubmoduleModel.Sub.map_smul_of_isUnit (D.productPolynomial_eval_ne_zero hp).isUnit (evalRow p e'),
    ← Determinant2.eval_row_mul_mult_matrix p D.productPolynomial_natDegree_le (e := e') (e' := e' + 2 * D.degree2) rfl, ← SubmoduleModel.Sub.map_map2]
  refine (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_comap_le2 _ _)).trans ?_
  rw [D.eval_shiftSpan_eq_eval_sections hp.1 (D.capped_index_le_shifted_length e h.ne')]
  exact D.eval_sections_monotone hp.1 (min_le_left _ _)

private theorem multMatrix_mul_shiftMatrix_comm (α β : K) (e : ℕ) : multMatrix D.productPolynomial_mul (e + 1) (e + 2 * D.degree2 + 1) * shiftMatrix α β e =
    shiftMatrix α β (e + 2 * D.degree2) * multMatrix D.productPolynomial_mul e (e + 2 * D.degree2) := by
  have := D.productPolynomial_natDegree_le
  have := Truncation.natDegree_linear_le_one α β
  rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix, Truncation.mulMatrix_mul_mulMatrix, Truncation.mulMatrix_mul_mulMatrix, mul_comm D.productPolynomial_mul] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem saturatedFamily_monotone : Monotone D.shiftPreimageFamily := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | hOneLeE4
  · exact (SubmoduleModel.Sub.eq_of_isEmpty _ _).le
  have h₁ := min_le_min_right (2 * D.degree2 + 1) h
  exact SubmoduleModel.Sub.comap_mono2 _ ((Determinant2.shift_span_le_iterated h₁ (D.capped_index_le_shifted_length e₂ hOneLeE4.ne')).trans
    (Determinant2.shift_span_mono (D.shiftSpan_le_sections h₁) _))

set_option linter.unusedSectionVars false in
theorem saturatedFamily_zero_eq_bot (e' : ℕ) : D.shiftPreimageFamily 0 e' = ⊥ := by
  dsimp only [shiftPreimageFamily]
  rw [Nat.zero_min]
  simp only [shiftSpan, SubmoduleModel.Sub.eq_of_isEmpty (D.sectionSubmodule 0) ⊥, SubmoduleModel.Sub.map_bot2, iSup_bot, D.comap_mul_product_bot]

set_option linter.unusedSectionVars false in
theorem word_saturatedFamily_and_sections {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    SubmoduleModel.Generated 𝒰 (Fin e') (D.shiftPreimageFamily e e') ∧ SubmoduleModel.Generated 𝒰 (Fin e') (D.sectionSubmodule e') := by
  have hG : ∀ n, SubmoduleModel.Generated 𝒰 (Fin n) (D.sectionSubmodule n) := fun n =>
    Determinant2.generated_iInf fun v => .map _ (Determinant2.generated_iInf fun j => .comap _ (h v _))
  exact ⟨.comap _ (Determinant2.generated_iSup fun i => .map _ (hG _)), hG e'⟩


private theorem exists_off_support_linear_ne_zero {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.IsAdapted p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have hFirstRowNeZero : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((LinearProducts.eventually_linearForm_ne_zero h).and
    (Filter.eventually_all.2 fun v => LinearProducts.eventually_linearForm_ne_zero (hFirstRowNeZero v))).exists
  exact ⟨point2 s, ⟨pointToModel_ne_zero s, hs'⟩, hs⟩

private theorem exists_off_support : ∃ p, D.IsAdapted p :=
  (D.exists_off_support_linear_ne_zero (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem shiftSpan_inf_map_linear {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.shiftSpan e (e' + 1) ⊓ (D.sectionSubmodule e').map (shiftMatrix α β e') = (D.shiftSpan e e').map (shiftMatrix α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.exists_off_support_linear_ne_zero h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : Truncation.ExactPolynomialComap D.sectionSubmodule (linearForm !![α, β; -q.2, q.1] 1) 1 := ⟨PolynomialAction2.natDegree_linear_form_le_one _ _, by
    rintro n _ rfl
    rw [show linearForm !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← shiftMatrix_eq_multMatrix]
    exact D.sections_comap_linear (by simpa using hq) n⟩
  refine le_antisymm (Determinant2.shift_span_inf_shift_le hg D.sections_closed_under_mul hs e j)
    (le_inf ?_ (SubmoduleModel.Sub.map_mono2 _ (D.shiftSpan_le_sections he)))
  rw [shiftMatrix_eq_multMatrix]
  exact Determinant2.map_shift_span_mult_matrix_le he (by have := Truncation.natDegree_linear_le_one α β; omega)

private theorem comap_linear_shiftSpan_inf_sections {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e') ⊓ D.sectionSubmodule e' = D.shiftSpan e e' := by
  refine le_antisymm ?_ (le_inf (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (le_inf_iff.1 (D.shiftSpan_inf_map_linear h he).ge).1) (D.shiftSpan_le_sections he))
  have h1 := SubmoduleModel.Sub.comap_mono2 (shiftMatrix α β e') (D.shiftSpan_inf_map_linear h he).le
  rw [SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_map_eq2, SubmoduleModel.Sub.comap_map_eq2, LinearProducts.comap_shiftMatrix_bot h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem comap_point_linear_shiftSpan {p : K × K} (hp : D.IsAdapted p) {e e' : ℕ} (he : e ≤ e') :
    (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix p.2 (-p.1) e') = D.shiftSpan e e' := by
  rw [← D.comap_linear_shiftSpan_inf_sections (LinearProducts.perp_pair_ne_zero hp.1) he, left_eq_inf, ← D.sections_comap_point_linear hp e']
  exact SubmoduleModel.Sub.comap_mono2 _ (D.shiftSpan_le_sections (Nat.le_succ_of_le he))

theorem dim_shiftSpan (e j : ℕ) : FiniteRankModel.size2 (D.shiftSpan e (e + j)) = FiniteRankModel.size2 (D.sectionSubmodule e) + j * D.rho2 e := by
  obtain ⟨p, hp⟩ := D.exists_off_support
  induction j with
  | zero => simp [shiftSpan_self]
  | succ j ih =>
    rw [← add_assoc, LinearProducts.dim_eq_eval_add_comap_shift hp.1, D.comap_point_linear_shiftSpan hp (Nat.le_add_right e j), ih,
      D.eval_shiftSpan_eq_eval_sections hp.1 (by omega), D.dim_eval_eq_dimensionIncrement hp]
    push_cast
    ring

private theorem dim_shiftSpan_of_le {e e' : ℕ} (h : e ≤ e') :
    FiniteRankModel.size2 (D.shiftSpan e e') = FiniteRankModel.size2 (D.sectionSubmodule e) + (e' - e : ℕ) * D.rho2 e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dim_shiftSpan, Nat.add_sub_cancel_left]

private theorem shiftSpan_eq_sections_of_large {e e' : ℕ} (he : 2 * D.degree2 < e) (h : e ≤ e') : D.shiftSpan e e' = D.sectionSubmodule e' := by
  refine FiniteRankModel.eq_of_le_of_dim_le (D.shiftSpan_le_sections h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dim_shiftSpan, D.dimensionIncrement_eq_full he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.degree2 := ⟨e - 2 * D.degree2, by omega⟩
  rw [show n + 2 * D.degree2 + j = n + j + 2 * D.degree2 by omega, dim_sections_shift, dim_sections_shift]
  push_cast
  linarith

theorem saturatedFamily_isSaturated (e : ℕ) : (D.shiftPreimageFamily e).IsSaturated2 := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | hOneLeE4
  · exact SubmoduleModel.Sub.eq_of_isEmpty _ _
  dsimp only [shiftPreimageFamily]
  rw [show e' + 1 + 2 * D.degree2 = e' + 2 * D.degree2 + 1 by omega, SubmoduleModel.Sub.comap_comap2, multMatrix_mul_shiftMatrix_comm, ← SubmoduleModel.Sub.comap_comap2,
    ← D.comap_linear_shiftSpan_inf_sections h (D.capped_index_le_shifted_length e hOneLeE4.ne'), SubmoduleModel.Sub.comap_inf2, comap_mul_product_sections_eq_top, inf_top_eq]

theorem saturatedFamily_eq_top_of_large {e : ℕ} (he : 2 * D.degree2 < e) (e' : ℕ) : D.shiftPreimageFamily e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | hOneLeE4
  · exact SubmoduleModel.Sub.eq_of_isEmpty _ _
  dsimp only [shiftPreimageFamily]
  rw [min_eq_right he, D.shiftSpan_eq_sections_of_large (by omega) (by omega), comap_mul_product_sections_eq_top]

theorem shiftSpan_le_saturatedFamily {e e' : ℕ} (h : e ≤ e') : D.shiftSpan e e' ≤ D.shiftPreimageFamily e e' := by
  refine SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_
  rcases le_or_gt e (2 * D.degree2 + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact Determinant2.map_shift_span_mult_matrix_le h (by have := D.productPolynomial_natDegree_le; omega)
  · rw [min_eq_right h2.le, D.shiftSpan_eq_sections_of_large (e := 2 * D.degree2 + 1) (e' := e' + 2 * D.degree2) (by omega) (by omega)]
    exact (SubmoduleModel.Sub.map_mono2 _ le_top).trans (D.range_mul_product_le_sections e')

theorem sections_le_saturatedFamily {e e' : ℕ} (h : e' ≤ e) : D.sectionSubmodule e' ≤ D.shiftPreimageFamily e e' :=
  (D.shiftSpan_self e').ge.trans ((D.shiftSpan_le_saturatedFamily le_rfl).trans (D.saturatedFamily_monotone h e'))

def generatedFamily (e : ℕ) : SaturatedFamily M := ⟨D.shiftPreimageFamily e, D.saturatedFamily_isSaturated e⟩

theorem eval_generatedFamily_off_support (e : ℕ) {p : K × K} (hp : D.IsAdapted p) : (D.generatedFamily e).eval2 p = (D.sectionSubmodule e).map (evalRow p e) :=
  le_antisymm (iSup_le fun e' => D.eval_saturatedFamily_le_sections hp e e')
    (le_iSup_of_le e (SubmoduleModel.Sub.map_mono2 _ (D.sections_le_saturatedFamily le_rfl)))

theorem growthRate_generatedFamily (e : ℕ) : (D.generatedFamily e).growthRate = D.rho2 e := by
  obtain ⟨p, hp⟩ := D.exists_off_support
  rw [← SaturatedFamily.dim_eval_eq_growthRate _ hp.1, D.eval_generatedFamily_off_support e hp, D.dim_eval_eq_dimensionIncrement hp]

theorem generatedFamily_hasFiniteDegree (e : ℕ) : (D.generatedFamily e).HasFiniteDegree := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.generatedFamily e).growthRate - FiniteRankModel.size2 ((D.generatedFamily e).b (e + j)) ≤
      e * D.rho2 e - FiniteRankModel.size2 (D.sectionSubmodule e) := fun j => by
    have := FiniteRankModel.dim_mono (D.shiftSpan_le_saturatedFamily (Nat.le_add_right e j))
    rw [dim_shiftSpan] at this
    rw [growthRate_generatedFamily]
    show _ - FiniteRankModel.size2 (D.shiftPreimageFamily e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.rho2 e - FiniteRankModel.size2 (D.sectionSubmodule e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (SaturatedFamily.monotone_growth_deficit _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem eval_generatedFamily_eq_diagonal (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.generatedFamily e).eval2 p = (D.shiftPreimageFamily e e).map (evalRow p e) := by
  obtain ⟨q, hq⟩ := D.exists_off_support
  have hlg : ∀ p : K × K, p ≠ 0 → FiniteRankModel.size2 (M := M) ((D.shiftPreimageFamily e e).map (evalRow p e)) =
      FiniteRankModel.size2 (D.shiftPreimageFamily e e) - FiniteRankModel.size2 (D.shiftPreimageFamily e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [eval_zero_length_eq_bot, FiniteRankModel.dim_bot]
    | succ e => exact SaturatedFamily.dim_eval_image_succ_eq_sub (D.generatedFamily (e + 1)) hp e
  have hq' : (D.shiftPreimageFamily e e).map (evalRow q e) = (D.sectionSubmodule e).map (evalRow q e) :=
    le_antisymm (D.eval_saturatedFamily_le_sections hq e e) (SubmoduleModel.Sub.map_mono2 _ (D.sections_le_saturatedFamily le_rfl))
  refine (FiniteRankModel.eq_of_le_of_dim_le (le_iSup_of_le e le_rfl) ?_).symm
  show FiniteRankModel.size2 ((D.generatedFamily e).eval2 p) ≤ FiniteRankModel.size2 ((D.shiftPreimageFamily e e).map (evalRow p e))
  rw [SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily, hlg p hp, ← hlg q hq.1, hq', D.dim_eval_eq_dimensionIncrement hq]

private theorem comap_linear_pow_shiftSpan {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.IsAdapted (kernelVector g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.shiftSpan e (e' + q)).comap2 (multMatrix (linearForm g 0 ^ q) e' (e' + q)) = D.shiftSpan e e' := by
  induction q with
  | zero => simp [Truncation.mulMatrix_one, SubmoduleModel.Sub.comap_one]
  | succ q ih =>
    have h := D.comap_point_linear_shiftSpan hoff (he.trans (Nat.le_add_right e' q))
    simp only [kernelVector, neg_neg] at h
    rw [← add_assoc, pow_succ', ← Truncation.mulMatrix_mul_mulMatrix (linearForm g 0) (e := e') (e' := e' + q)
      (by have := PolynomialAction2.natDegree_linear_form_pow_le g 0 q; omega), ← SubmoduleModel.Sub.comap_comap2,
      show multMatrix (linearForm g 0) (e' + q) (e' + q + 1) = shiftMatrix (g 0 0) (g 0 1) (e' + q) by rw [shiftMatrix_eq_multMatrix]; rfl, h, ih]

theorem map_shiftSpan_eq_jets {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.IsAdapted (kernelVector g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.shiftSpan e (e + j)).map (truncInvSymPow g q _) = (D.generatedFamily e).jets g q := by
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ ?_
  · rw [Truncation.map_jet_eq_comap_map_trunc hg]
    exact le_iSup_of_le (e + j) (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.comap_mono2 _ (D.shiftSpan_le_saturatedFamily (Nat.le_add_right e j))))
  obtain ⟨n, hn, hELeN⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [SaturatedFamily.val_jet _ hg, growthRate_generatedFamily, hn]
  have h1 := FiniteRankModel.dim_eq_map_add_ker (truncInvSymPow g q (n + q)) (D.shiftSpan e (n + q))
  rw [Determinant2.ker_trunc_inv_sym_pow hg, inf_comm, ← SubmoduleModel.Sub.map_comap_eq2, Truncation.dim_map_of_comap_bot (comap_multMatrix_bot
    (pow_ne_zero _ (PolynomialAction2.linearForm_zero_ne_zero hg)) n q (PolynomialAction2.natDegree_linear_form_pow_le g 0 q)),
    D.comap_linear_pow_shiftSpan hoff hELeN, D.dim_shiftSpan_of_le (by omega : e ≤ n + q), D.dim_shiftSpan_of_le hELeN,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem generatedFamily_le_of_sections_le {e : ℕ} {𝔟 : SaturatedFamily M} (h : D.sectionSubmodule e ≤ 𝔟.b e) : D.generatedFamily e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.sectionSubmodule E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (Truncation.ExactPolynomialComap.X_pow2 𝔟.sat i).comap_eq E (E + i) rfl]
    exact SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((Truncation.map_X_pow_le_of_stable D.sections_closed_under_mul E i i le_rfl).trans h)
  refine SaturatedFamily.le_iff_pointwise.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | hOneLeE4
  · exact (SubmoduleModel.Sub.eq_of_isEmpty _ _).le
  rw [← (Truncation.exactComap_linearFormProduct 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.degree2) (by rw [twice_totalRadius_eq_sum])]
  exact SubmoduleModel.Sub.comap_mono2 _ ((Determinant2.shift_span_mono (key _ (e - min e (2 * D.degree2 + 1)) (by omega)) _).trans
    (Determinant2.shift_span_le_of_shift_stable 𝔟.sat.mul (D.capped_index_le_shifted_length e hOneLeE4.ne')))

theorem generated_steps_finite_range : (Set.range fun a => D.generatedFamily (D.stepIndex a)).Finite :=
  ((Set.finite_Iic (2 * D.degree2 + 1)).image D.generatedFamily).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.stepIndex a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [generatedFamily, shiftPreimageFamily, min_assoc, min_self])
theorem generated_steps_antitone : Antitone fun a => D.generatedFamily (D.stepIndex a) :=
  fun _ _ h => SaturatedFamily.le_iff_pointwise.2 (D.saturatedFamily_monotone (D.stepIndex_antitone h))
theorem generated_steps_left_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.generatedFamily (D.stepIndex s) = D.generatedFamily (D.stepIndex a) :=
  (D.stepIndex_left_constant a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem exists_generated_step_top : ∃ a, D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊤ :=
  ⟨-D.degree2, SaturatedFamily.ext (funext fun e' => (D.saturatedFamily_eq_top_of_large D.twice_totalRadius_lt_low_index e').trans (SaturatedFamily.const_top_apply e').symm)⟩
theorem exists_generated_step_bot : ∃ a, D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊥ :=
  ⟨D.degree2 + 1, SaturatedFamily.ext (funext fun e' => by rw [D.high_stepIndex_eq_zero]; exact (D.saturatedFamily_zero_eq_bot e').trans (SaturatedFamily.const_bot_apply e').symm)⟩
def supportFiltration : SaturatedFiltration M :=
  ⟨fun a => D.generatedFamily (D.stepIndex a), D.generated_steps_finite_range, fun _ => D.generatedFamily_hasFiniteDegree _, D.generated_steps_antitone, D.generated_steps_left_constant, D.exists_generated_step_top, D.exists_generated_step_bot⟩
abbrev h (D : Data2 M k) (hMassOne : M.mass2 = 1) : SaturatedFiltration M := D.supportFiltration
end Data2
end LocalModels
end AuxiliaryTheory
