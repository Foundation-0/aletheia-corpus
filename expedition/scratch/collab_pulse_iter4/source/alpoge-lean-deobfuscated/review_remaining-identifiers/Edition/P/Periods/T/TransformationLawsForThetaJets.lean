/- Reading edition
Differentiates translated theta series to derive transformation formulas for first and
second moments and a determinant identity for the transformation matrix.
-/

import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants
import P.Periods.S.SymmetricSquareMatrixDeterminant
import P.Periods.T.ThetaTransformationUnderSymplecticMaps

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

section
variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : ShiftCompatibleCorrespondence ν} {κ : ℂ} {A : Matrix ν ν ℂ}

omit [DecidableEq ν] in
theorem theta_term_translate (h : Ω.IsSymm) (c a : V ν) (l : ν → ℤ) : ex (sym c a) * term Ω (a + c) l =
    ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * (ex (2 * (characteristicShift c l ⬝ᵥ remaining_condition Ω a)) * term Ω c l) := by
  have e₁ : characteristicShift (a + c) l = hcLe2 a.1 + characteristicShift c l := funext fun i => by simp [characteristicShift, hcLe2]; ring
  have e₂ : ∀ b : V ν, (fun i => 2 * (l i : ℂ) + b.1 i) = 2 • characteristicShift b l - hcLe2 b.1 := fun b =>
    funext fun i => by simp [characteristicShift, hcLe2]; ring
  rw [term, term, e₂, e₂, e₁]
  simp only [← ex_add2, sym, remaining_condition, ofReal_sub, ← complexify_dotProduct, Prod.fst_add, Prod.snd_add, complexify_add, mulVec_add,
    add_dotProduct, dotProduct_add, two_smul, sub_dotProduct, dotProduct_mulVec_symm h (hcLe2 a.1) (characteristicShift c l),
    dotProduct_comm (hcLe2 c.2)]
  congr 1
  ring

theorem hasDerivAt_theta_series_shift (h : (Ω.map im).PosDef) (c : V ν) (z : ν → ℂ) (j : ν) :
    HasDerivAt (fun s : ℂ => ∑' l, ex (s * (2 * (characteristicShift c l ⬝ᵥ z))) * (characteristicShift c l j * term Ω c l))
      (Real.pi * I * ∑' l, 2 * (characteristicShift c l ⬝ᵥ z) * (characteristicShift c l j * term Ω c l)) 0 := by
  obtain ⟨ε, hε, K, hK⟩ := term_bound_near_period h c (Real.pi * (2 * ‖z‖) + 1)
  refine hasDerivAt_dominated_ex_tsum one_pos ((summable_exp_neg_abs.mul_left K).mul_left
    (Real.exp ((Real.pi * (2 * ‖z‖) + 1) * ∑ i, |c.1 i|))) fun l s hs => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK Ω (fun _ _ => by simpa using hε.le) l) (Real.exp_pos _).le)
  have h1 (i) : ‖characteristicShift c l i‖ ≤ |c.1 i| + |(l i : ℝ)| := (norm_add_le _ _).trans (by simp [add_comm])
  have h2 : ‖characteristicShift c l ⬝ᵥ z‖ ≤ ‖z‖ * ∑ i, (|c.1 i| + |(l i : ℝ)|) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul (norm_le_pi_norm z i) (h1 i) (norm_nonneg _) (norm_nonneg _)
  have h3 := Finset.single_le_sum (f := fun i => |c.1 i| + |(l i : ℝ)|) (fun _ _ => by positivity) (Finset.mem_univ j)
  rw [norm_mul, norm_mul, ← mul_assoc (Real.exp _), ← Real.exp_add, norm_ex, ← mul_add, ← Finset.sum_add_distrib,
    add_mul, one_mul, Real.exp_add, ← mul_assoc (Real.exp _), mul_assoc Real.pi, ← mul_neg]
  gcongr
  · refine (neg_le_abs _).trans ((abs_im_le_norm _).trans ?_)
    rw [norm_mul, norm_mul, mul_assoc, Complex.norm_two]
    exact (mul_le_of_le_one_left (by positivity) (mem_ball_zero_iff.1 hs).le).trans (by gcongr)
  · linarith [h1 j, Real.add_one_le_exp (∑ i, (|c.1 i| + |(l i : ℝ)|))]

theorem hasDerivAt_theta_jet_along_line (h : CellAssignment Ω) (c a : V ν) (j : ν) :
    HasDerivAt (fun t : ℝ => ex (sym c (t • a)) * jets Ω (t • a + c) (some j))
      (a.1 j * thetaChar Ω c + Real.pi * I * ∑' l, 2 * (characteristicShift c l ⬝ᵥ remaining_condition Ω a) * (characteristicShift c l j * term Ω c l)) 0 := by
  have h1 : HasDerivAt (fun s : ℂ => ex (s * s * (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a))) 0 0 := by
    simpa [ex] using ((((hasDerivAt_id' (0 : ℂ)).mul (hasDerivAt_id' 0)).mul_const (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a)).const_mul
      (Real.pi * I)).cexp
  have h2 := ((((hasDerivAt_id' (0 : ℝ)).mul_const (a.1 j)).ofReal_comp).mul (hasDerivAt_translate_theta_char h c a)).add
    (HasDerivAt.comp_ofReal (z := 0) (h1.mul (hasDerivAt_theta_series_shift h.2 c (remaining_condition Ω a) j)))
  convert h2 using 1
  · funext t
    have h3 := ((summable_jet_term h.2 (t • a + c) (some j)).of_norm.hasSum.sub
      ((summable_jet_term h.2 (t • a + c) none).of_norm.hasSum.mul_left ((t * a.1 j : ℝ) : ℂ))).mul_left
        (ex (sym c (t • a)))
    rw [← jet_eq_truncatedFamily_split, ← jet_eq_truncatedFamily_split, jets_none_eq_theta h.1] at h3
    rw [Pi.add_apply, Pi.mul_apply, Pi.mul_apply, translateWitt, ofReal_one, one_mul, mul_left_comm, ← sub_eq_iff_eq_add',
      ← mul_sub, ← h3.tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have h4 := theta_term_translate h.1 c (t • a) l
    simp only [periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      mul_left_comm 2 (t : ℂ), ← mul_assoc (t : ℂ) t] at h4
    simp only [Option.elim, characteristicShift, Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_add]
    linear_combination ((l j : ℂ) + c.1 j) * h4
  · simp [ex, translateWitt, sym]

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.first_theta_jet_transform (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W)
    (hA : ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) (c : V ν) (j : ν) : jets Ω c (some j) =
      κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c)) * ∑ i, jets W (T.map c + scaledShiftPoint 2 T.cellsFromWires) (some i) * A i j := by
  obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
  have h1 := hasDerivAt_translate_theta_char hPos22 c a
  simp only [h.translate_theta_transform2 c, map_smul] at h1
  have h2 := h1.unique ((hasDerivAt_translate_theta_char hW (T.map c + scaledShiftPoint 2 T.cellsFromWires) (T.map a)).const_mul _)
  rw [hA, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h2
  simp [h2, dotProduct]

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_second_derivative_transformation (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W)
    (hA : ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) (j k : ν) : ∃ δ, ∀ c d, d = T.map c + scaledShiftPoint 2 T.cellsFromWires →
      ∑' l, characteristicShift c l j * characteristicShift c l k * term Ω c l = κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c)) *
        (thetaChar W d * δ + ∑' l, (characteristicShift d l ᵥ* A) j * (characteristicShift d l ᵥ* A) k * term W d l) := by
  obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨a, ha⟩ := P.surjective (Pi.single k 1)
  refine ⟨(∑ i, (T.map a).1 i * A i j - a.1 j) / (2 * Real.pi * I), fun c d hd => ?_⟩
  have h1 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasDerivAt_theta_jet_along_line hW d (T.map a) i).mul_const (A i j)).const_mul (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c)))
  have h2 := (hasDerivAt_theta_jet_along_line hPos22 c a j).unique (h1.congr_of_eventuallyEq (.of_forall fun t => by
    simp only [h.first_theta_jet_transform hPos22 hW hA, hd, map_add, map_smul, ← T.sym_map c, PiIExponential.sym_add_left, PiIExponential.sym_add_right,
      ofReal_add, PiIExponential.ex_add, add_assoc, mul_assoc, ← Finset.mul_sum]
    ring))
  have h3 (i) : Summable fun l => (characteristicShift d l ᵥ* A) k * (characteristicShift d l i * term W d l) * A i j := by
    simp only [vecMul, dotProduct, Finset.sum_mul]
    exact summable_sum fun m _ => (((summable_monomial_mul_term hW.2 d [m, i]).of_norm.mul_left (A m k)).mul_right
      (A i j)).congr fun l => by simp only [List.map, List.prod_cons, List.prod_nil]; ring
  have h4 : ∑' l, (characteristicShift d l ᵥ* A) j * (characteristicShift d l ᵥ* A) k * term W d l =
      ∑ i, (∑' l, (characteristicShift d l ᵥ* A) k * (characteristicShift d l i * term W d l)) * A i j := by
    simp only [← tsum_mul_right]
    rw [← Summable.tsum_finsetSum fun i _ => h3 i]
    refine tsum_congr fun l => ?_
    rw [vecMul, dotProduct, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∑' l, characteristicShift c l j * characteristicShift c l k * term Ω c l = ∑' l, characteristicShift c l k * (characteristicShift c l j * term Ω c l) :=
    tsum_congr fun l => by ring
  have hSumMulComm : ∑ i, (T.map a).1 i * (thetaChar W d * A i j) = thetaChar W d * ∑ i, (T.map a).1 i * A i j := by
    simp only [Finset.mul_sum, mul_left_comm]
  simp only [hA, ← hP, ha, dotProduct_mulVec, dotProduct_single_one, mul_assoc, tsum_mul_left, add_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, h.2.2 c, translateWitt, ofReal_one, one_mul, ← hd, hSumMulComm] at h2
  have h7 := two_pi_I_ne_zero
  rw [h4, h5, ← mul_right_inj' h7, ← mul_div_assoc, mul_left_comm, mul_add, mul_div_cancel₀ _ h7]
  linear_combination h2

end

variable {g : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : ShiftCompatibleCorrespondence (Fin g)} {κ : ℂ}

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_quadraticThetaJet_transformation (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) :
    ∃ B : Matrix (Option (SymmetricIndex g)) (Option (SymmetricIndex g)) ℂ, B.det ^ 4 = κ ^ (8 * (g + 1)) ∧ ∀ c,
      quadraticThetaJet Ω c = (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c))) • quadraticThetaJet W (T.map c + scaledShiftPoint 2 T.cellsFromWires) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  obtain ⟨B, hB, hq⟩ := exists_quadratic_monomial_transform A
  choose δ hδ using h.exists_second_derivative_transformation hPos22 hW hper
  refine ⟨of fun q p => q.elim (p.elim 1 fun p => δ p.1.1 p.1.2) fun q => p.elim 0 (B q), ?_,
    fun c => funext fun p => ?_⟩
  · rw [pow_mul, ← hA, pow_right_comm, ← hB, ← det_reindex_self (Equiv.optionEquivSumPUnit.{0} _)]
    congr 1
    convert det_fromBlocks_zero₁₂ B (of fun (_ : PUnit.{1}) p => δ p.1.1 p.1.2) 1 using 2
    · ext (i | i) (j | j) <;> simp
    · simp
  cases p with
  | none => simp [vecMul, dotProduct, Fintype.sum_option, quadratic_jet_none_eq_theta_char hPos22.1, quadratic_jet_none_eq_theta_char hW.1, h.2.2 c, translateWitt, mul_assoc]
  | some p =>
    rw [quadratic_jet_eq_tsum, Pi.smul_apply, vecMul, dotProduct, Fintype.sum_option, quadratic_jet_none_eq_theta_char hW.1]
    refine (hδ _ _ c _ rfl).trans (congrArg₂ (· * ·) rfl (congrArg₂ (· + ·) rfl ?_))
    simp only [quadratic_jet_eq_tsum, hq, Option.elim, of_apply, ← tsum_mul_right, Finset.sum_mul]
    rw [← Summable.tsum_finsetSum fun q _ => ?_]
    · exact tsum_congr fun l => Finset.sum_congr rfl fun q _ => mul_right_comm _ _ _
    · simpa using (summable_monomial_mul_term hW.2 _ [q.1.1, q.1.2]).of_norm.mul_right (B q p)

end PeriodLatticeRealization
