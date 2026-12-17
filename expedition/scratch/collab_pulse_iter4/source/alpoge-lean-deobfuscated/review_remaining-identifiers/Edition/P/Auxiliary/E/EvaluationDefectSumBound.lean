/- Reading edition
Bounds kernels of evaluation at zero through a zero-shift matrix, controls degrees and
volumes by size-log costs, then combines these estimates to bound the prime-weighted sum
of local evaluation defects.
-/

module
public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.E.EvaluationRowsAndTruncation
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations

@[expose] public section

open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.EvaluationDefects
open SubmoduleModel SubmoduleModel.Sub LocalModels ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k)

abbrev zeroShift (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) ℤ := shiftMatrix 1 0 e

theorem cast_zero_shift (e : ℕ) : intMatrixCast ℚ (zeroShift e) = shiftMatrix 1 0 e := by
  ext
  simp [intMatrixCast, zeroShift, shiftMatrix, apply_ite]

theorem select_succ_mul_zero_shift (e : ℕ) : coordinateMatrix ℤ (Fin.succ : Fin e → Fin (e + 1)) * zeroShift e = 1 := by
  ext
  simp [coordinateMatrix_mul, zeroShift, shiftMatrix, Matrix.one_apply, Fin.ext_iff]

theorem ker_eval_zero_sections_eq_shift (h₀ : E.IsAdapted (0, 1)) (e : ℕ) :
    infKer (ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) = mapIntMatrix (zeroShift e) (E.sectionSubmodule e) := by
  have hoff : E.IsAdapted (0, -1) := ⟨by simp, fun v => by simpa [LocalModels.Data2.ratio_scalar_descends] using h₀.2 v⟩
  have hbot := LocalModels.comap_evalRow_bot_eq_map_shiftMatrix (M := A.M) (p := ((0 : ℚ), (1 : ℚ))) (by simp) e
  simp only [neg_zero] at hbot
  simp only [infKer, mapIntMatrix, cast_ev, Int.cast_zero, hbot, cast_zero_shift]
  rw [← LocalModels.Data2.sections_comap_linear (D := E.toData2) hoff e, SubmoduleModel.Sub.map_comap_eq2, inf_comm]

theorem degree_zero_shift_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) :
    d.deg (mapIntMatrix (zeroShift e) S) ≤ d.deg S + 2 * sizeLogCost (2 * e + 1) := by
  set p : Matrix (Fin e) (Fin (e + 1)) ℤ := coordinateMatrix ℤ Fin.succ
  have hT : A.Generated (mapIntMatrix (zeroShift e) S) := generated_map _ hS
  have hDoubleMapEq : mapIntMatrix p (mapIntMatrix (zeroShift e) S) = S := by
    rw [mapIntMatrix, mapIntMatrix, SubmoduleModel.Sub.map_map2, intMatrixCast_mul_eq_one ℚ (select_succ_mul_zero_shift e), SubmoduleModel.Sub.map_one2]
  have hnorm : entriesBoundedBy (intMatrixCast ℚ p) 1 := fun i j => by
    simp [intMatrixCast, p, coordinateMatrix]
    split_ifs <;> simp
  have hWitness := d.rationalVolume_le_of_entriesBoundedBy hT one_pos hnorm
  rw [d.rationalVolume_intMatrixCast hT] at hWitness
  simp [DegreeTheory.volume3, hDoubleMapEq, show e + 1 + e = 2 * e + 1 by ring] at hWitness
  have hMappedValueNonneg : 0 ≤ A.tau2 p (mapIntMatrix (zeroShift e) S) := by simp [tau_eq_toReal_extendedTau (d.summable _ _ hT)]
  linarith [d.nonpos _ (generated_inf_ker p hT)]

theorem volume_eval_zero_le {e : ℕ} {S : A.M.Sub (Fin e)} (hS : A.Generated S) : d.volume3 S (ev 0 e) ≤ 2 * sizeLogCost (e + 1) := by
  have hnorm : entriesBoundedBy (intMatrixCast ℚ (ev 0 e)) 1 := fun k i => by
    simp [intMatrixCast, ev_apply, abs_pow, pow_le_one₀]
  simpa [d.rationalVolume_intMatrixCast hS] using d.rationalVolume_le_of_entriesBoundedBy hS one_pos hnorm

theorem tau_eval_zero_le_degree_sub (h₀ : E.IsAdapted (0, 1)) (e : ℕ) : A.tau2 (ev 0 (e + 1)) (E.sectionSubmodule (e + 1)) ≤
    d.deg (E.sectionSubmodule e) - d.deg (E.sectionSubmodule (e + 1)) + 4 * sizeLogCost (2 * e + 2) := by
  have hW := generated_sections_of_finite_basic E.toData2 E.fin
  have hAtLevelE := ker_eval_zero_sections_eq_shift E h₀ e ▸ degree_zero_shift_le d (hW e)
  have hWitness := volume_eval_zero_le d (hW (e + 1))
  unfold DegreeTheory.volume3 at hWitness
  linarith [d.nonpos _ (generated_map (intMatrixCast ℚ (ev 0 (e + 1))) (hW (e + 1))),
    sizeLogCost_mono (show e + 1 + 1 ≤ 2 * e + 2 by omega), sizeLogCost_mono (show 2 * e + 1 ≤ 2 * e + 2 by omega)]

theorem one_le_height_of_totalRadius_pos (hR : 1 ≤ E.degree2) : 1 ≤ E.H := by
  obtain ⟨v⟩ : Nonempty (Fin k) := by
    by_contra hk
    simp [LocalModels.Data2.degree2, not_nonempty_iff.1 hk] at hR
  by_contra hH
  have hz : E.mappedLift v = 0 := by
    ext i j
    have h := Finset.sup_le_iff.1 (E.bound v) (i, j) (Finset.mem_univ _)
    simp only [Matrix.zero_apply] at h ⊢
    omega
  simpa [hz] using E.one v

theorem tower_error_le {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * sizeLogCost (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have hOneLeHCast : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have hEightRLeCube : (2 : ℝ) * (4 * R) ≤ (2 * H * R) ^ 3 := by
    have h := one_le_mul_of_one_le_of_one_le hOneLeHCast hR1
    nlinarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ R) hOneLeHCast,
      mul_le_mul h h zero_le_one (by positivity)]
  have hLogPowLe := Real.log_le_log (by positivity) hEightRLeCube
  simp only [sizeLogCost, Real.log_pow] at hLogPowLe ⊢
  push_cast at hLogPowLe ⊢
  nlinarith [mul_le_mul_of_nonneg_left hLogPowLe (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)]

def totalLocalDefect (ℓ : Nat.Primes) : ℝ := ∑ e ∈ Finset.range (2 * E.degree2), A.localDefect ℓ (ev 0 (e + 1)) (E.sectionSubmodule (e + 1))

theorem total_local_defect_nonneg (ℓ : Nat.Primes) : 0 ≤ totalLocalDefect E ℓ :=
  Finset.sum_nonneg fun _ _ => by simp [localDefect_eq_toReal]

theorem sum_defect_log_le_neg_degree (h₀ : E.IsAdapted (0, 1)) (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, totalLocalDefect E ℓ * Real.log ℓ ≤ -d.deg (E.sectionSubmodule (2 * E.degree2)) + 2 * E.degree2 * (4 * sizeLogCost (4 * E.degree2)) := by
  have hW := generated_sections_of_finite_basic E.toData2 E.fin
  simp only [totalLocalDefect, mul_comm _ (Real.log _), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum
    (g := fun e => d.deg (E.sectionSubmodule e) - d.deg (E.sectionSubmodule (e + 1)) + 4 * sizeLogCost (4 * E.degree2)) fun e he => ?_).trans ?_
  · have h := tau_eval_zero_le_degree_sub d E h₀ e
    unfold ArithmeticModel.tau2 at h
    linarith [(summable_log_mul_localDefect (d.summable (ev 0 (e + 1)) _ (hW (e + 1)))).sum_le_tsum s fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (by simp [localDefect_eq_toReal]),
      sizeLogCost_mono (show 2 * e + 2 ≤ 4 * E.degree2 by simp at he; omega)]
  · rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun e => d.deg (E.sectionSubmodule e)), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    push_cast
    linarith [d.nonpos _ (hW 0)]

theorem sum_defect_log_le_global_bound {C₀ C : ℝ} (hC₀ : d.SectionDegreeAndDefectBound C₀) (hC : C₀ + 96 ≤ C) (h₀ : E.IsAdapted (0, 1))
    (s : Finset Nat.Primes) :
    ∑ ℓ ∈ s, totalLocalDefect E ℓ * Real.log ℓ ≤ ∑ v, d.D (E.z v) + C * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2) := by
  rcases Nat.eq_zero_or_pos E.degree2 with hR | hR
  · simp [totalLocalDefect, hR, Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)]
  have hH := one_le_height_of_totalRadius_pos E hR
  have hL : 0 ≤ Real.log (2 * E.H * E.degree2) := Real.log_nonneg (by norm_cast; nlinarith)
  have hNegSumBound := (hC₀ E (2 * E.degree2) (by omega) hR).1
  rw [Finset.sum_neg_distrib] at hNegSumBound
  nlinarith [sum_defect_log_le_neg_degree d E h₀ s, tower_error_le hR hH,
    mul_le_mul_of_nonneg_right hC (mul_nonneg (sq_nonneg (E.degree2 : ℝ)) hL)]

end AuxiliaryTheory.EvaluationDefects
