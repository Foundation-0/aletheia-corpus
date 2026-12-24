/- Reading edition
Proves section dimension formulas and defines D.eval2 for Data2, then over an
infinite field K builds generatedFamily and supportFiltration with jet and eval laws.
-/

module

public import P.Auxiliary.S.SupportDataAndPolynomialFamilies
import P.Auxiliary.S.ShiftStableMonotoneStepFamilies
import P.Auxiliary.P.PolynomialShiftSpansAndEvaluation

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
    D.sectionSpace e = ⨅ v, MonotoneStepFamilies.symPowStepFamily (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

private theorem twice_totalRadius_eq_sum : 2 * D.totalRadius = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem sections_eq_iInf_jet_comap (e : ℕ) : D.sectionSpace e = ⨅ v, (jetStepSpace (D.z v) (D.R v)).comap2 (truncInvSymPow (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => MonotoneStepFamilies.eq_comap_truncInvSymPow (D.det v) (D.shifted_steps_monotone v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem sections_closed_under_mul : GradedSubspaceFamily.IsShiftStable D.sectionSpace := fun α β e => le_iInf fun v =>
  (SubmoduleModel.Sub.map_mono2 _ (iInf_le _ v)).trans (MonotoneStepFamilies.isShiftStable_symPowMap (D.det v) (D.shifted_steps_monotone v) α β e)

theorem sections_comap_linear {α β : K} (h : D.IsAdapted (β, -α)) (e : ℕ) : (D.sectionSpace (e + 1)).comap2 (shiftMatrix α β e) = D.sectionSpace e := by
  rw [sections_eq_iInf_node_spaces, sections_eq_iInf_node_spaces, FiniteRankModel.comap_iInf2]
  exact iInf_congr fun v => MonotoneStepFamilies.comap_shiftMatrix_symPowMap (D.det v) (D.shifted_steps_monotone v)
    (by simpa [formValue, sub_eq_add_neg] using h.2 v) e

private theorem sections_comap_point_linear {p : K × K} (hp : D.IsAdapted p) (e : ℕ) :
    (D.sectionSpace (e + 1)).comap2 (shiftMatrix p.2 (-p.1) e) = D.sectionSpace e := by
  have h := D.sections_comap_linear (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : shiftMatrix p.2 (-p.1) e = (-1 : K) • shiftMatrix (-p.2) p.1 e := by
    ext i j
    simp only [shiftMatrix, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, SubmoduleModel.Sub.comap_smul_of_isUnit isUnit_one.neg, h]

private theorem productPolynomial_natDegree_le : D.denominatorPolynomial.natDegree ≤ 2 * D.totalRadius := by
  rw [twice_totalRadius_eq_sum]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)

private theorem comap_mul_product_bot (e : ℕ) : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (multMatrix D.denominatorPolynomial e (e + 2 * D.totalRadius)) ⊥ = ⊥ :=
  comap_multMatrix_bot (PolynomialTruncation.linearFormProduct_ne_zero _ D.det) e _ D.productPolynomial_natDegree_le

private theorem joint_jet_map_exact (e : ℕ) :
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) (PolynomialTruncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) (e + 2 * D.totalRadius)) ⊤ = ⊤ ∧
      SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (PolynomialTruncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) (e + 2 * D.totalRadius)) ⊥ =
        SubmoduleModel.Sub.map (multMatrix D.denominatorPolynomial e (e + 2 * D.totalRadius)) ⊤ := by
  rw [twice_totalRadius_eq_sum]
  exact distinct_chart_jet_matrix D.g D.det D.pairwise_first_rows_independent (fun v => 2 * D.R v) e

private theorem sections_eq_joint_jet_comap (e : ℕ) : D.sectionSpace e = (PolynomialTruncation.sigmaSub (fun v => 2 * D.R v) fun v =>
    jetStepSpace (D.z v) (D.R v)).comap2 (PolynomialTruncation.stackedTruncMatrix D.g (fun v => 2 * D.R v) e) := by
  rw [PolynomialTruncation.comap_sigmaSub_stacked, sections_eq_iInf_jet_comap]

theorem range_mul_product_le_sections (e : ℕ) :
    SubmoduleModel.Sub.map (M := M.toSubmoduleModel) (multMatrix D.denominatorPolynomial e (e + 2 * D.totalRadius)) ⊤ ≤ D.sectionSpace (e + 2 * D.totalRadius) := by
  rw [← (D.joint_jet_map_exact e).2, sections_eq_joint_jet_comap]
  exact SubmoduleModel.Sub.comap_mono2 _ bot_le

private theorem comap_mul_product_sections_eq_top (e : ℕ) : (D.sectionSpace (e + 2 * D.totalRadius)).comap2 (multMatrix D.denominatorPolynomial e (e + 2 * D.totalRadius)) = ⊤ :=
  top_unique (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (D.range_mul_product_le_sections e))

private theorem eval_zero_length_eq_bot (p : K × K) (A : M.Sub (Fin 0)) : A.map (evalRow p 0) = ⊥ := by
  rw [SubmoduleModel.Sub.eq_of_isEmpty A ⊥, SubmoduleModel.Sub.map_bot2]

theorem dim_eval_eq_dimensionIncrement {p : K × K} (hp : D.IsAdapted p) (e : ℕ) :
    FiniteRankModel.relativeDimension (M := M) ((D.sectionSpace e).map (evalRow p e)) = D.sectionLengthIncrement e := by
  rcases e with _ | e
  · rw [eval_zero_length_eq_bot, FiniteRankModel.dim_bot, sectionLengthIncrement, sub_self]
  · rw [sectionLengthIncrement, GradedSaturation.dim_eq_eval_add_comap_shift hp.1 (D.sectionSpace (e + 1)), D.sections_comap_point_linear hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem eval_sections_monotone {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.sectionSpace e).map (evalRow p e) :=
  GradedSaturation.monotone_eval_image D.sections_closed_under_mul hp

private theorem dim_sections_shift_aux (e : ℕ) :
    FiniteRankModel.relativeDimension (D.sectionSpace (e + 2 * D.totalRadius)) = e * M.mass2 + ∑ v, ((D.z v).firstMoment + D.R v * M.mass2) := by
  obtain ⟨hMapTop, ker⟩ := D.joint_jet_map_exact e
  rw [PolynomialTruncation.dim_eq_map_add_comap_of_exact (D.comap_mul_product_bot e) ker, comap_mul_product_sections_eq_top, sections_eq_joint_jet_comap, SubmoduleModel.Sub.map_comap_eq2, hMapTop,
    top_inf_eq, PolynomialTruncation.dim_sigmaSub, FiniteRankModel.dim_top, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).firstMoment_add_eq_step_sum, jetStepSpace, size_productSub, Finset.sum_range]

private theorem dimensionIncrement_eq_full {e : ℕ} (he : 2 * D.totalRadius < e) : D.sectionLengthIncrement e = M.mass2 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.totalRadius := ⟨e - 1 - 2 * D.totalRadius, by omega⟩
  rw [sectionLengthIncrement, show d + 1 + 2 * D.totalRadius - 1 = d + 2 * D.totalRadius by omega, dim_sections_shift_aux, dim_sections_shift_aux]
  push_cast
  ring

theorem eval_sections_eq_top {p : K × K} (hp : D.IsAdapted p) {e : ℕ} (he : 2 * D.totalRadius < e) : (D.sectionSpace e).map (evalRow p e) = ⊤ :=
  PolynomialTruncation.eq_of_le_of_dim_le2 le_top ((D.dim_eval_eq_dimensionIncrement hp e).trans (D.dimensionIncrement_eq_full he)).ge

theorem dim_sections_shift (e : ℕ) :
    FiniteRankModel.relativeDimension (D.sectionSpace (e + 2 * D.totalRadius)) = e * M.mass2 + ∑ v, ((D.z v).firstMoment + D.R v * M.mass2) := D.dim_sections_shift_aux e

private theorem stepIndex_antitone : Antitone D.stepIndex := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem stepIndex_left_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.stepIndex s = D.stepIndex a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [stepIndex, stepIndex, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem twice_totalRadius_lt_low_index : 2 * D.totalRadius < D.stepIndex (-D.totalRadius) := by
  rw [stepIndex, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem high_stepIndex_eq_zero : D.stepIndex (D.totalRadius + 1) = 0 := by
  rw [stepIndex, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem eval_steps_form_filtration (p : K × K) (hp : D.IsAdapted p) : IsFiltration fun a => (D.sectionSpace (D.stepIndex a)).map (evalRow p _) := by
  refine IsFiltration.of_left_const_of_bounded (fun a b h => D.eval_sections_monotone hp.1 (D.stepIndex_antitone h)) (fun a => ?_)
    ⟨_, D.eval_sections_eq_top hp D.twice_totalRadius_lt_low_index⟩ ⟨D.totalRadius + 1, by rw [high_stepIndex_eq_zero, eval_zero_length_eq_bot]⟩
  obtain ⟨ε, hε, h⟩ := D.stepIndex_left_constant a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def eval2 (p : K × K) : M.F := if hp : D.IsAdapted p then (D.eval_steps_form_filtration p hp).toFiltration3 else 0
theorem eval_step_eq_map {p : K × K} (hp : D.IsAdapted p) (a : ℝ) : (D.eval2 p).step a = (D.sectionSpace (D.stepIndex a)).map (evalRow p _) := by
  simp [eval2, hp]

theorem shiftSpan_self (e : ℕ) : D.shiftSpan e e = D.sectionSpace e := MonotoneStepFamilies.shift_span_self _
theorem shiftSpan_le_sections {e e' : ℕ} (h : e ≤ e') : D.shiftSpan e e' ≤ D.sectionSpace e' := MonotoneStepFamilies.shift_span_le_of_shift_stable D.sections_closed_under_mul h

private theorem eval_shiftSpan_eq_eval_sections {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.shiftSpan e e').map (evalRow p e') = (D.sectionSpace e).map (evalRow p e) := MonotoneStepFamilies.map_shift_span_eval_row hp h

private theorem shiftSpan_mono_source {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.shiftSpan e E ≤ D.shiftSpan e' E :=
  (MonotoneStepFamilies.shift_span_le_iterated h h').trans (MonotoneStepFamilies.shift_span_mono (D.shiftSpan_le_sections h) E)

variable [Infinite K]

private theorem exists_off_support_linear_ne_zero {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.IsAdapted p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.formValue v (point2 s) ≠ 0 :=
    eventually_all.2 fun v => GradedSaturation.eventually_linearForm_ne_zero fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (GradedSaturation.eventually_linearForm_ne_zero h)).exists
  exact ⟨point2 s, ⟨pointToModel_ne_zero s, hs⟩, hl⟩

private theorem exists_off_support : ∃ p, D.IsAdapted p := (D.exists_off_support_linear_ne_zero (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem shiftSpan_inf_map_linear {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.shiftSpan e (e' + 1) ⊓ (D.sectionSpace e').map (shiftMatrix α β e') = (D.shiftSpan e e').map (shiftMatrix α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (SubmoduleModel.Sub.map_mono2 _ (D.shiftSpan_le_sections he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.exists_off_support_linear_ne_zero h
    refine MonotoneStepFamilies.shift_span_inf_shift_le (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.sections_closed_under_mul
      ⟨PolynomialAction2.natDegree_linear_form_le_one _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (SubmoduleModel.Sub.comap2 · _) (shiftMatrix_eq_multMatrix p.2 (-p.1) d).symm).trans (D.sections_comap_point_linear hp d)
  · rw [shiftMatrix_eq_multMatrix]
    exact MonotoneStepFamilies.map_shift_span_mult_matrix_le he (by have := PolynomialTruncation.natDegree_linear_le_one α β; omega)

private theorem comap_linear_shiftSpan_inf_sections {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix α β e') ⊓ D.sectionSpace e' = D.shiftSpan e e' := by
  have := congrArg (SubmoduleModel.Sub.comap2 (shiftMatrix α β e')) (D.shiftSpan_inf_map_linear h he)
  rwa [SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_map_eq2, SubmoduleModel.Sub.comap_map_eq2, GradedSaturation.comap_shiftMatrix_bot h, sup_bot_eq, sup_bot_eq] at this

private theorem comap_point_linear_shiftSpan {p : K × K} (hp : D.IsAdapted p) {e e' : ℕ} (he : e ≤ e') :
    (D.shiftSpan e (e' + 1)).comap2 (shiftMatrix p.2 (-p.1) e') = D.shiftSpan e e' := by
  rw [← D.comap_linear_shiftSpan_inf_sections (GradedSaturation.perp_pair_ne_zero hp.1) he, left_eq_inf, ← D.sections_comap_point_linear hp]
  exact SubmoduleModel.Sub.comap_mono2 _ (D.shiftSpan_le_sections (he.trans e'.le_succ))

theorem dim_shiftSpan (e j : ℕ) : FiniteRankModel.relativeDimension (D.shiftSpan e (e + j)) = FiniteRankModel.relativeDimension (D.sectionSpace e) + j * D.sectionLengthIncrement e := by
  obtain ⟨p, hp⟩ := D.exists_off_support
  induction j with
  | zero => simpa using congrArg FiniteRankModel.relativeDimension (D.shiftSpan_self e)
  | succ j ih =>
    rw [← add_assoc, GradedSaturation.dim_eq_eval_add_comap_shift hp.1 (D.shiftSpan e (e + j + 1)), D.comap_point_linear_shiftSpan hp (Nat.le_add_right e j), ih,
      D.eval_shiftSpan_eq_eval_sections hp.1 (by omega), D.dim_eval_eq_dimensionIncrement hp]
    push_cast
    ring

private theorem shiftSpan_eq_sections_of_large {e e' : ℕ} (he : 2 * D.totalRadius < e) (h : e ≤ e') : D.shiftSpan e e' = D.sectionSpace e' := by
  refine PolynomialTruncation.eq_of_le_of_dim_le2 (D.shiftSpan_le_sections h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [dim_shiftSpan, D.dimensionIncrement_eq_full he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.totalRadius := ⟨e - 2 * D.totalRadius, by omega⟩
  rw [add_right_comm, dim_sections_shift, dim_sections_shift]
  push_cast
  ring

omit [Infinite K] in
private theorem capped_index_le_shifted_length (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.totalRadius + 1) ≤ e' + 2 * D.totalRadius := by omega

theorem saturatedFamily_isSaturated (e : ℕ) : (D.saturatedFamilyAt e).IsSaturated2 := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | hePrimeNeZero
  · exact SubmoduleModel.Sub.eq_of_isEmpty _ _
  have deg := D.productPolynomial_natDegree_le
  have lin := PolynomialTruncation.natDegree_linear_le_one α β
  have comm : multMatrix D.denominatorPolynomial (e' + 1) (e' + 2 * D.totalRadius + 1) * shiftMatrix α β e' =
      shiftMatrix α β (e' + 2 * D.totalRadius) * multMatrix D.denominatorPolynomial e' (e' + 2 * D.totalRadius) := by
    rw [shiftMatrix_eq_multMatrix, shiftMatrix_eq_multMatrix, PolynomialTruncation.mulMatrix_mul_mulMatrix _ (by omega), PolynomialTruncation.mulMatrix_mul_mulMatrix _ (by omega),
      mul_comm D.denominatorPolynomial]
  rw [saturatedFamilyAt, saturatedFamilyAt, add_right_comm e' 1, SubmoduleModel.Sub.comap_comap2, comm, ← SubmoduleModel.Sub.comap_comap2,
    ← D.comap_linear_shiftSpan_inf_sections h (D.capped_index_le_shifted_length e hePrimeNeZero), SubmoduleModel.Sub.comap_inf2, comap_mul_product_sections_eq_top, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem saturatedFamily_monotone : Monotone D.saturatedFamilyAt := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | hePrimeNeZero
  · exact (SubmoduleModel.Sub.eq_of_isEmpty _ _).le
  · exact SubmoduleModel.Sub.comap_mono2 _ (D.shiftSpan_mono_source (min_le_min_right _ h) (D.capped_index_le_shifted_length e₂ hePrimeNeZero))

set_option linter.unusedSectionVars false in
theorem saturatedFamily_zero_eq_bot (e' : ℕ) : D.saturatedFamilyAt 0 e' = ⊥ := by
  have bot : D.shiftSpan 0 (e' + 2 * D.totalRadius) = ⊥ :=
    (congrArg (MonotoneStepFamilies.monomialShiftSpan · _) (SubmoduleModel.Sub.eq_of_isEmpty (D.sectionSpace 0) ⊥)).trans (MonotoneStepFamilies.shift_span_bot _ _)
  rw [saturatedFamilyAt, Nat.zero_min, bot, comap_mul_product_bot]

theorem saturatedFamily_eq_top_of_large {e : ℕ} (he : 2 * D.totalRadius < e) (e' : ℕ) : D.saturatedFamilyAt e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | hePrimeNeZero
  · exact SubmoduleModel.Sub.eq_of_isEmpty _ _
  · rw [saturatedFamilyAt, D.shiftSpan_eq_sections_of_large (by omega) (D.capped_index_le_shifted_length e hePrimeNeZero), comap_mul_product_sections_eq_top]

theorem shiftSpan_le_saturatedFamily {e e' : ℕ} (h : e ≤ e') : D.shiftSpan e e' ≤ D.saturatedFamilyAt e e' := by
  rcases lt_or_ge (2 * D.totalRadius) e with he | he
  · exact le_top.trans_eq (D.saturatedFamily_eq_top_of_large he e').symm
  · rw [saturatedFamilyAt, min_eq_left (he.trans (Nat.le_succ _))]
    exact SubmoduleModel.Sub.map_le_iff_le_comap2.1 (MonotoneStepFamilies.map_shift_span_mult_matrix_le h (by have := D.productPolynomial_natDegree_le; omega))

theorem sections_le_saturatedFamily {e e' : ℕ} (h : e' ≤ e) : D.sectionSpace e' ≤ D.saturatedFamilyAt e e' :=
  (D.shiftSpan_self e').ge.trans ((D.shiftSpan_le_saturatedFamily le_rfl).trans (D.saturatedFamily_monotone h e'))

omit [Infinite K] in
private theorem productPolynomial_eval_ne_zero {p : K × K} (hp : D.IsAdapted p) : PolynomialAction2.val p (2 * D.totalRadius) D.denominatorPolynomial ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), PolynomialAction2.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, linearForm (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [PolynomialAction2.val_eq_sum_coeff]
    | insert v s hvNotMem ih =>
      rw [Finset.sum_insert hvNotMem, Finset.prod_insert hvNotMem, PolynomialAction2.val_mul p (PolynomialAction2.natDegree_linear_form_pow_le _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => PolynomialAction2.natDegree_linear_form_pow_le _ _ _)),
        PolynomialAction2.val_linearForm_pow]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [twice_totalRadius_eq_sum]
  exact prod _

omit [Infinite K] in
private theorem eval_saturatedFamily_le_sections {p : K × K} (hp : D.IsAdapted p) (e e' : ℕ) :
    (D.saturatedFamilyAt e e').map (evalRow p e') ≤ (D.sectionSpace e).map (evalRow p e) := by
  rcases eq_or_ne e' 0 with rfl | hePrimeNeZero
  · exact (eval_zero_length_eq_bot p _).trans_le bot_le
  rw [← SubmoduleModel.Sub.map_smul_of_isUnit (D.productPolynomial_eval_ne_zero hp).isUnit, ← MonotoneStepFamilies.eval_row_mul_mult_matrix p D.productPolynomial_natDegree_le rfl,
    ← SubmoduleModel.Sub.map_map2]
  refine (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_comap_le2 _ _)).trans ?_
  rw [D.eval_shiftSpan_eq_eval_sections hp.1 (D.capped_index_le_shifted_length e hePrimeNeZero)]
  exact D.eval_sections_monotone hp.1 (min_le_left _ _)

private theorem eval_diagonal_eq_eval_sections {p : K × K} (hp : D.IsAdapted p) (e : ℕ) :
    (D.saturatedFamilyAt e e).map (evalRow p e) = (D.sectionSpace e).map (evalRow p e) :=
  (D.eval_saturatedFamily_le_sections hp e e).antisymm (SubmoduleModel.Sub.map_mono2 _ (D.sections_le_saturatedFamily le_rfl))

def generatedFamily (e : ℕ) : SaturatedFamily M := ⟨D.saturatedFamilyAt e, D.saturatedFamily_isSaturated e⟩

private theorem eval_generatedFamily_off_aux (e : ℕ) {p : K × K} (hp : D.IsAdapted p) : (D.generatedFamily e).eval2 p = (D.sectionSpace e).map (evalRow p e) :=
  le_antisymm (iSup_le (D.eval_saturatedFamily_le_sections hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.eval_diagonal_eq_eval_sections hp e).ge)

theorem growthRate_generatedFamily (e : ℕ) : (D.generatedFamily e).growthRate = D.sectionLengthIncrement e := by
  obtain ⟨p, hp⟩ := D.exists_off_support
  rw [← SaturatedFamily.dim_eval_eq_growthRate _ hp.1, D.eval_generatedFamily_off_aux e hp, D.dim_eval_eq_dimensionIncrement hp]

theorem generatedFamily_hasFiniteDegree (e : ℕ) : (D.generatedFamily e).HasFiniteDegree := by
  refine ⟨e * D.sectionLengthIncrement e - FiniteRankModel.relativeDimension (D.sectionSpace e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.generatedFamily e).monotone_growth_deficit (Nat.le_add_left j e)).trans ?_
  have low : FiniteRankModel.relativeDimension (D.shiftSpan e (e + j)) ≤ FiniteRankModel.relativeDimension ((D.generatedFamily e).b (e + j)) :=
    FiniteRankModel.dim_mono (D.shiftSpan_le_saturatedFamily (Nat.le_add_right e j))
  rw [dim_shiftSpan] at low
  simp only [growthRate_generatedFamily, Nat.cast_add]
  linarith

theorem eval_generatedFamily_eq_diagonal (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.generatedFamily e).eval2 p = (D.saturatedFamilyAt e e).map (evalRow p e) := by
  refine (PolynomialTruncation.eq_of_le_of_dim_le2 (le_iSup (α := M.Sub Unit) (fun e' => ((D.generatedFamily e).b e').map (evalRow p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.exists_off_support
  rw [show (⨆ e', _) = (D.generatedFamily e).eval2 p from rfl, SaturatedFamily.dim_eval_eq_growthRate _ hp, growthRate_generatedFamily, ← D.dim_eval_eq_dimensionIncrement hp', ← D.eval_diagonal_eq_eval_sections hp']
  rcases e with _ | e
  · rw [eval_zero_length_eq_bot, eval_zero_length_eq_bot]
  · exact ((D.generatedFamily _).dim_eval_image_succ_eq_sub hp'.1 e).trans ((D.generatedFamily _).dim_eval_image_succ_eq_sub hp e).symm

theorem eval_generatedFamily_off_support (e : ℕ) {p : K × K} (hp : D.IsAdapted p) : (D.generatedFamily e).eval2 p = (D.sectionSpace e).map (evalRow p e) :=
  D.eval_generatedFamily_off_aux e hp

private theorem comap_linear_pow_shiftSpan {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.IsAdapted (firstRowKernelVector g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.shiftSpan e (e' + q)).comap2 (multMatrix (linearForm g 0 ^ q) e' (e' + q)) = D.shiftSpan e e' := by
  induction q with
  | zero => exact (congrArg (SubmoduleModel.Sub.comap2 · _) (PolynomialTruncation.mulMatrix_one e')).trans (SubmoduleModel.Sub.comap_one _)
  | succ q ih =>
    have step := D.comap_point_linear_shiftSpan hoff (he.trans (Nat.le_add_right e' q))
    rw [firstRowKernelVector, neg_neg, shiftMatrix_eq_multMatrix] at step
    rw [pow_succ', ← PolynomialTruncation.mulMatrix_mul_mulMatrix _ (e' := e' + q) (by have := PolynomialAction2.natDegree_linear_form_pow_le g 0 q; omega),
      ← SubmoduleModel.Sub.comap_comap2, ← ih]
    exact congrArg _ step

theorem map_shiftSpan_eq_jets {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.IsAdapted (firstRowKernelVector g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.shiftSpan e (e + j)).map (truncInvSymPow g q _) = (D.generatedFamily e).jets g q := by
  refine PolynomialTruncation.eq_of_le_of_dim_le2 ?_ (le_of_eq ?_)
  · refine (SubmoduleModel.Sub.map_mono2 _ (D.shiftSpan_le_saturatedFamily (Nat.le_add_right e j))).trans ?_
    rw [PolynomialTruncation.map_jet_eq_comap_map_trunc hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.generatedFamily e).b n).comap2 (symPowMatrix g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := PolynomialTruncation.dim_eq_map_add_comap_of_exact (comap_multMatrix_bot (pow_ne_zero q (PolynomialAction2.linearForm_zero_ne_zero hg)) (e + i) q
      (PolynomialAction2.natDegree_linear_form_pow_le g 0 q)) (MonotoneStepFamilies.ker_trunc_inv_sym_pow hg q (e + i)) (D.shiftSpan e (e + i + q))
    rw [D.comap_linear_pow_shiftSpan hoff (Nat.le_add_right e i), add_assoc, dim_shiftSpan, dim_shiftSpan, Nat.cast_add] at count
    rw [SaturatedFamily.val_jet _ hg, growthRate_generatedFamily]
    linarith

theorem generatedFamily_le_of_sections_le {e : ℕ} {𝔟 : SaturatedFamily M} (h : D.sectionSpace e ≤ 𝔟.b e) : D.generatedFamily e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.exists_off_support
  have below : ∀ d ≤ e, D.sectionSpace d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.sections_comap_point_linear hp, ← 𝔟.sat _ _ d (GradedSaturation.perp_pair_ne_zero hp.1)]
    exact SubmoduleModel.Sub.comap_mono2 _ ih) h hd
  refine SaturatedFamily.le_iff_pointwise.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | hePrimeNeZero
  · exact (SubmoduleModel.Sub.eq_of_isEmpty _ _).le
  rw [← (PolynomialTruncation.exactComap_linearFormProduct 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.totalRadius) (by rw [twice_totalRadius_eq_sum])]
  exact SubmoduleModel.Sub.comap_mono2 _ ((MonotoneStepFamilies.shift_span_mono (below _ (min_le_left _ _)) _).trans
    (MonotoneStepFamilies.shift_span_le_of_shift_stable 𝔟.sat.mul (D.capped_index_le_shifted_length e hePrimeNeZero)))

set_option linter.unusedSectionVars false in
theorem word_saturatedFamily_and_sections {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, SubmoduleModel.Generated 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    SubmoduleModel.Generated 𝒰 (Fin e') (D.saturatedFamilyAt e e') ∧ SubmoduleModel.Generated 𝒰 (Fin e') (D.sectionSpace e') := by
  have word : ∀ n, SubmoduleModel.Generated 𝒰 (Fin n) (D.sectionSpace n) := fun n =>
    MonotoneStepFamilies.generated_iInf fun v => (MonotoneStepFamilies.generated_iInf fun j => (h v _).comap _).map _
  exact ⟨(MonotoneStepFamilies.generated_iSup fun i => (word _).map _).comap _, word e'⟩

theorem generated_steps_finite_range : (Set.range fun a => D.generatedFamily (D.stepIndex a)).Finite := by
  refine ((Set.finite_Iic (2 * D.totalRadius + 1)).image D.generatedFamily).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.stepIndex a) (2 * D.totalRadius + 1), Set.mem_Iic.2 (min_le_right _ _), SaturatedFamily.ext (funext fun e' => ?_)⟩
  simp only [generatedFamily, saturatedFamilyAt]
  rw [min_assoc, min_self]
theorem generated_steps_antitone : Antitone fun a => D.generatedFamily (D.stepIndex a) := fun _ _ h => D.saturatedFamily_monotone (D.stepIndex_antitone h)
theorem generated_steps_left_constant (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.generatedFamily (D.stepIndex s) = D.generatedFamily (D.stepIndex a) :=
  (D.stepIndex_left_constant a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem exists_generated_step_top : ∃ a, D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊤ :=
  ⟨-D.totalRadius, SaturatedFamily.ext (funext fun e => (D.saturatedFamily_eq_top_of_large D.twice_totalRadius_lt_low_index e).trans (SaturatedFamily.const_top_apply e).symm)⟩
theorem exists_generated_step_bot : ∃ a, D.generatedFamily (D.stepIndex a) = SaturatedFamily.const ⊥ :=
  ⟨D.totalRadius + 1, SaturatedFamily.ext (funext fun e => (D.high_stepIndex_eq_zero ▸ D.saturatedFamily_zero_eq_bot e).trans (SaturatedFamily.const_bot_apply e).symm)⟩
def supportFiltration : SaturatedFiltration M :=
  ⟨fun a => D.generatedFamily (D.stepIndex a), D.generated_steps_finite_range, fun _ => D.generatedFamily_hasFiniteDegree _, D.generated_steps_antitone, D.generated_steps_left_constant, D.exists_generated_step_top, D.exists_generated_step_bot⟩
abbrev h (D : Data2 M k) (hMassOne : M.mass2 = 1) : SaturatedFiltration M := D.supportFiltration
end Data2
end LocalModels
end AuxiliaryTheory
