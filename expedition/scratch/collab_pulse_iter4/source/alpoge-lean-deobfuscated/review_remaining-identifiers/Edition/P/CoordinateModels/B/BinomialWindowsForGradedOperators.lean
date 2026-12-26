/- Reading edition
Builds window polynomials and binomial coefficient sequences to filter graded operators,
proving degree and coefficient vanishing bounds and placing filtered window vectors inside
coefficient spaces of shifted step data.
-/

module

public import P.PrimeCoordinates.A.AffineBinomialShiftErrorBound
public import P.PrimeCoordinates.B.BinomialEndomorphismShiftBounds
import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AffineLine
open LocalModels FiniteRankModel MetricCone AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (G : IntegerGrading M)

theorem diagonal_finset_sum_smul {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.subst_computed_inputs (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.subst_computed_inputs (c j) :=
  G.ext_mul_proj fun i => by
    simp only [G.diagonal_mul_proj, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem diagonal_zero2 : G.subst_computed_inputs (fun _ => 0) = 0 := G.ext_mul_proj fun i => by simp [G.diagonal_mul_proj]
theorem diagonal_range_le_projection_range {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : endoRange (G.subst_computed_inputs c) ≤ endoRange (G.prob s) := by
  rw [endoRange_le_iff_mul_eq (G.setProj_idempotent s), IntegerGrading.prob, ← G.diagonal_mul2]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem apply_mem_to_submodule (f : M.toSubmoduleModel.endomorphismAlgebra) (v : M.W) : f.1 v ∈ toSubmodule2 (endoRange f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem diagonal_mem_upperTail {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.subst_computed_inputs c).1 v ∈ toSubmodule2 (G.upperTail i) :=
  toSubmodule_mono (G.upperTail_eq_range_setProj i ▸ diagonal_range_le_projection_range G fun H hH => h H (not_le.1 hH)) (apply_mem_to_submodule _ v)
theorem diagonal_mem_lowerTail {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.subst_computed_inputs c).1 v ∈ toSubmodule2 (G.lowerTail i) :=
  toSubmodule_mono (G.lowerTail_eq_range_setProj i ▸ diagonal_range_le_projection_range G fun H hH => h H (not_lt.1 hH)) (apply_mem_to_submodule _ v)
theorem diagonal_eq_on_projection {s : Set ℤ} {v : M.W} (hWitness : (G.prob s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.subst_computed_inputs c).1 v = (G.subst_computed_inputs c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← hWitness]
  change (G.subst_computed_inputs c * G.prob s).1 v = (G.subst_computed_inputs c' * G.prob s).1 v
  rw [IntegerGrading.prob, ← G.diagonal_mul2, ← G.diagonal_mul2, e]
theorem neg_choose_succ_eq_add (b : ℤ) (n : ℕ) :
    binomialSequence K (-1) (b + 1) (n + 1) = binomialSequence K (-1) b n + binomialSequence K (-1) b (n + 1) := by
  funext i
  simp only [binomialSequence, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem binomial_shiftBound_of_neg_one {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n))) (R n : ℕ) :
    HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact neg_choose_shift_bound G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [FiltrationSteps.affine_choose_zero, G.diagonal_one2]
      exact HasShiftBound.one2
    · rw [Nat.cast_succ, AffineLine.neg_choose_succ_eq_add, G.diagonal_add2]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def affineLineGrading : M.F := G.filtration.translate2 (-(1 / 2))
def oppositeAffineGrading : M.F := G.w'.translate2 (1 / 2)

theorem affineLineGrading_step (a : ℝ) : (affineLineGrading G).step a = G.upperTail ⌈a⌉ := by
  rw [affineLineGrading, Filtration2.step_translate, G.filtration_step2, sub_neg_eq_add, add_sub_cancel_right]
theorem oppositeAffineGrading_step (a : ℝ) : (oppositeAffineGrading G).step a = G.lowerTail (1 - ⌈a⌉) := by
  rw [oppositeAffineGrading, Filtration2.step_translate, G.oppositeFiltration_step, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem affine_firstMoments_add_eq_zero : (affineLineGrading G).mean2 + (oppositeAffineGrading G).mean2 = 0 := by
  rw [affineLineGrading, oppositeAffineGrading, Filtration2.degree_translate, Filtration2.degree_translate, G.isOpposite_filtrations.mean2]
  ring
theorem shifted_steps_isCompl (R : ℕ) (m : ℤ) :
    IsCompl ((normalizeTrunc R (affineLineGrading G)).step m) ((normalizeTrunc R (oppositeAffineGrading G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, normalize_trunc_step, normalize_trunc_step, affineLineGrading_step,
    oppositeAffineGrading_step, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.isCompl_step_of_no_atom m
def component2 (b : M.F) (R : ℕ) : ThreePointData M :=
  ⟨normalizeTrunc R (affineLineGrading G), normalizeTrunc R (oppositeAffineGrading G), normalizeTrunc R b, R, boundedBy_rounded_truncation _ _, boundedBy_rounded_truncation _ _,
    boundedBy_rounded_truncation _ _, shifted_steps_isCompl G R⟩

theorem coefficientSpace_le_sections (T : ThreePointData M) (e : ℕ) : coefficientSpace T.A T.A' T.P e T.R ≤ T.exists_geometric_base_change.sectionSubmodule e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := mem_coefficientSpace_iff.1 hf
  fin_cases v
  · refine ⟨f, (mem_sigmaTensor_iff _ _).2 fun j => (h₁ j).1, ?_⟩
    show act2 M.W (symPowMatrix 1 e) f = f
    rw [symPowMatrix_one, arithmeticAction_one_apply]
  · refine ⟨fun j => f j.rev, (mem_sigmaTensor_iff _ _).2 fun j => ?_,
      funext fun i => (ThreePointData.symPow_swap_action_eq_rev e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨act2 M.W (binomialMatrix K e) f, (mem_sigmaTensor_iff _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [ThreePointData.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show act2 M.W (symPowMatrix (ThreePointData.threeBranchMatrices K 2) e) _ = f
      rw [arithmeticAction_comp_apply, mul_eq_one_comm.1 (ThreePointData.binomialMatrix_mul_symPow_sub_one e), arithmeticAction_one_apply]
def windowPolynomial (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem step_le_real_step_sub_nat (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (normalizeTrunc R z).step ((R : ℝ) - n) := by
  exact_mod_cast step_le_normalizeTrunc z (R := R) (m := R - n) (by omega)

theorem windowPolynomial_of_mem (h : H ∈ Set.Icc (-R : ℤ) R) : windowPolynomial K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem window_coeff_zero_of_low_grade {i : ℕ} (h : H < R - i) : (windowPolynomial K R m H).coeff i = 0 := by
  unfold windowPolynomial
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem window_coeff_zero_of_high_grade {i : ℕ} (h : (R + m : ℤ) - i < H) : (windowPolynomial K R m H).coeff i = 0 := by
  unfold windowPolynomial
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem windowPolynomial_degree_lt : (windowPolynomial K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact window_coeff_zero_of_high_grade (by have := hH.1; omega)
  · rw [windowPolynomial, if_neg hH, coeff_zero]

private theorem windowPolynomial_natDegree_lt : (windowPolynomial K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : windowPolynomial K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 windowPolynomial_degree_lt

theorem windowPolynomial_taylor_coeff (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (windowPolynomial K R m H)).coeff j =
    if m ≤ j then binomialSequence K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [windowPolynomial_of_mem h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [binomialSequence, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem windowPolynomial_eval (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (windowPolynomial K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [windowPolynomial_of_mem h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def filteredWindow (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.subst_computed_inputs fun H => (windowPolynomial K R m H).coeff i).1 v

theorem filteredWindow_linear_coeff_sum (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • filteredWindow G R m v i =
      (G.subst_computed_inputs fun H => (T (windowPolynomial K R m H)).coeff r).1 v := by
  have e : (fun H => (T (windowPolynomial K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (windowPolynomial K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ windowPolynomial_natDegree_lt]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, diagonal_finset_sum_smul G]
  simp [filteredWindow]
variable {b : M.F} {v : M.W}

theorem filteredWindow_mem_coefficientSpace (low : ∀ n, HasShiftBound (fun l : ℤ => b.step l) n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)))
    (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ toSubmodule2 (b.step (R - m : ℤ))) :
    filteredWindow G R m v ∈ (coefficientSpace (component2 G b R).A (component2 G b R).A' (component2 G b R).P (2 * R + m + 1) R).1 := by
  refine mem_coefficientSpace_iff.2 ⟨fun i => ⟨toSubmodule_mono (step_le_real_step_sub_nat _ _) ?_, toSubmodule_mono (step_le_real_step_sub_nat _ _) ?_⟩, fun j => ?_⟩
  · rw [affineLineGrading_step, Int.ceil_intCast]
    exact diagonal_mem_upperTail G (fun H hH => window_coeff_zero_of_low_grade hH) v
  · rw [oppositeAffineGrading_step, Int.ceil_intCast]
    exact diagonal_mem_lowerTail G (fun H hH => window_coeff_zero_of_high_grade (by have := i.2; omega)) v
  have h := filteredWindow_linear_coeff_sum G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    diagonal_eq_on_projection G hWitness fun H hH => windowPolynomial_taylor_coeff hH j] at h
  refine toSubmodule_mono (step_le_normalizeTrunc b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := binomial_shiftBound_of_neg_one G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, diagonal_zero2 G]
    exact zero_mem _
theorem eval_filteredWindow (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    act2 M.W (evalRow (t, 1) _) (filteredWindow G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.subst_computed_inputs fun H => t⁻¹ ^ H).1 v := by
  have h := filteredWindow_linear_coeff_sum G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [arithmeticAction_apply, evalRow, one_pow, mul_one]
  rw [h, diagonal_eq_on_projection G hWitness (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => windowPolynomial_eval hH ht, G.diagonal_smul2]
  rfl
theorem diagonal_mem_genericFiber_step [Infinite K]
    (low : ∀ n, HasShiftBound (fun l : ℤ => b.step l) n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)))
    (hWitness : (G.prob (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ toSubmodule2 (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.subst_computed_inputs fun H => t⁻¹ ^ H).1 v ∈ toSubmodule2 (((component2 G b R).exists_geometric_base_change.supportFiltration.eval2 (t, 1)).step l) := by
  have hp : (component2 G b R).exists_geometric_base_change.IsAdapted (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [Data2.ratio_scalar_descends, ThreePointData.exists_geometric_base_change, ThreePointData.threeBranchMatrices, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (component2 G b R).exists_geometric_base_change.stepIndex ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [Data2.stepIndex, ThreePointData.totalRadius_eq_three_mul, component2]
    omega
  rw [Data2.supportFiltration_eval_of_adapted _ hp, Data2.eval_step_eq_map _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← eval_filteredWindow G hWitness h₀]
  exact ⟨_, coefficientSpace_le_sections _ _ (filteredWindow_mem_coefficientSpace G low hWitness hb), rfl⟩
end AuxiliaryTheory.CoordinateModels.AffineLine
