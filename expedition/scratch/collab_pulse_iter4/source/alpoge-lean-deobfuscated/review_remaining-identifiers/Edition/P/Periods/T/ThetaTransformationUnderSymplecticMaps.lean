/- Reading edition
Relates theta values and theta jets at two period matrices that are linked by a symplectic
lattice map. The relation is a nonzero scalar, an exponential phase and a matrix with
controlled determinant.
-/

import P.Periods.S.SymplecticThetaTransformationData
import P.Periods.T.ThetaJetAnalyticityAndDerivatives
import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν] {Ω W : Matrix ν ν ℂ} {T : ShiftCompatibleCorrespondence ν} {κ : ℂ}

omit [DecidableEq ν] in
theorem norm_ex_real_eq_one (t : ℝ) : ‖ex t‖ = 1 := by simp [norm_ex]

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.translate_theta_transform2 (h : T.IsThetaTransformation Ω W κ) (c a : V ν) : translateWitt 1 c (thetaChar Ω) a =
    κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c)) * translateWitt 1 (T.map c + scaledShiftPoint 2 T.cellsFromWires) (thetaChar W) (T.map a) := by
  rw [translateWitt, h.2.2, translateWitt, translateWitt, map_add, add_assoc, ← T.sym_map, PiIExponential.sym_add_left, PiIExponential.sym_add_right]
  simp only [ofReal_one, one_mul, ofReal_add, PiIExponential.ex_add]
  ring

theorem det_option_block_eq (A : Matrix ν ν ℂ) :
    (of fun j k : Option ν => j.elim (k.elim 1 fun _ => 0) fun j => k.elim 0 (A j)).det = A.det := by
  rw [← det_reindex_self (Equiv.optionEquivSumPUnit.{0} ν)]
  convert det_fromBlocks_zero₂₁ A (0 : Matrix ν PUnit.{1} ℂ) 1 using 2
  · ext (i | i) (j | j) <;> simp
  · simp

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_jet_transformation_matrix (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) :
    ∃ B : Matrix (Option ν) (Option ν) ℂ, B.det ^ 4 = κ ^ 8 ∧ ∀ c,
      jets Ω c = (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c))) • jets W (T.map c + scaledShiftPoint 2 T.cellsFromWires) ᵥ* B := by
  obtain ⟨A, hA, hper⟩ := h.2.1
  refine ⟨_, by rw [det_option_block_eq A, hA], fun c => funext fun j => ?_⟩
  cases j with
  | none =>
    have := h.translate_theta_transform2 c 0
    simp only [translateWitt, map_zero, zero_add, sym, Prod.fst_zero, Prod.snd_zero, dotProduct_zero, sub_zero,
      ofReal_zero, mul_zero, PiIExponential.ex_zero, one_mul] at this
    simp [vecMul, dotProduct, Fintype.sum_option, jets_none_eq_theta hPos22.1, jets_none_eq_theta hW.1, this, sym]
  | some j =>
    obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
    obtain ⟨a, ha⟩ := P.surjective (Pi.single j 1)
    have h1 := hasDerivAt_translate_theta_char hPos22 c a
    have h2 := (hasDerivAt_translate_theta_char hW (T.map c + scaledShiftPoint 2 T.cellsFromWires) (T.map a)).const_mul
      (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map c)))
    simp only [h.translate_theta_transform2 c, map_smul] at h1
    have h3 := h1.unique h2
    rw [hper, ← hP, ha, dotProduct_single_one, mul_left_comm, mul_right_inj' two_pi_I_ne_zero] at h3
    simp [h3, vecMul, dotProduct, Fintype.sum_option]

theorem ShiftCompatibleCorrespondence.exists_affineCompatible_transformation (T : ShiftCompatibleCorrespondence ν) :
    ∃ γ : ThetaCharTransformation ν, ∀ Ω W κ, CellAssignment Ω → CellAssignment W → T.IsThetaTransformation Ω W κ → γ.AffineCompatible Ω W := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaledShiftPoint n l) = scaledShiftPoint n l' := fun n l =>
    (T.inverseMap l).imp fun l' e => by rw [scaledShiftPoint, scaledShiftPoint, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaledShiftPoint 2 T.cellsFromWires)),
    fun a => ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map a)), fun n a a' => ?_, ⟨T.cellsFromWires, by simp⟩,
    fun a => norm_ex_real_eq_one _, fun M l _ => ?_⟩, fun Ω W κ hPos22 hW h => ⟨κ, h.1, fun a => ?_, fun A => ?_⟩⟩
  · simp only [CongruentModLattice, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.forwardMap l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, scaledShiftPoint, scaledShiftPoint, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, scaledShiftPoint, scaledShiftPoint, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right, PiIExponential.sym_latticePoint, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.cellsFromWires.1 ⬝ᵥ l'.2 - T.cellsFromWires.2 ⬝ᵥ l'.1)]
    generalize T.cellsFromWires.1 ⬝ᵥ l'.2 - T.cellsFromWires.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring
  · simp [h.2.2 a, translateWitt, mul_assoc]
  · obtain ⟨B, hB, hj⟩ := h.exists_jet_transformation_matrix hPos22 hW
    have e : (of fun i j => jets Ω (A i) j) = of (fun i j => (κ * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map (A i)))) *
        ((of fun i j => jets W (T.map (A i) + scaledShiftPoint 2 T.cellsFromWires) j) * B) i j) := by
      ext i j
      rw [of_apply, hj]
      rfl
    rw [jetDeterminant, e, det_mul_column, det_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, mul_pow, mul_pow _ B.det, hB, jetDeterminant]
    simp only [Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight]
    ring

theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_scaled_witness (h : T.IsThetaTransformation Ω W κ) (c : V ν) : ∃ a, ‖thetaChar Ω a‖ = ‖κ‖ * ‖thetaChar W c‖ := by
  refine ⟨T.map.symm (c - scaledShiftPoint 2 T.cellsFromWires), ?_⟩
  rw [h.2.2, translateWitt, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_ex_real_eq_one, one_mul]

end PeriodLatticeRealization
