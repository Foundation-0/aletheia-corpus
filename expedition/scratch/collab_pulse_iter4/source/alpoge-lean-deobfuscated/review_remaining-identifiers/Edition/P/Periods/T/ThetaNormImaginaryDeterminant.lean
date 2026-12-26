/- Reading edition
Tracks how theta norms times the determinant of the imaginary part transform under forward
reduction steps and proves a uniform lower bound for the fourth power of the theta
supremum times this determinant.
-/

import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants
import P.Periods.T.ThetaJetTranslationAndNonvanishing
import P.Periods.F.ForwardThetaTransformationsAndJets
import P.Periods.E.ExplicitThetaReductionParameters

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem ShiftCompatibleCorrespondence.IsThetaTransformation.exists_theta_norm_eq_scaled {W : Matrix (Fin g) (Fin g) ℂ} {T : ShiftCompatibleCorrespondence (Fin g)} {κ : ℂ}
    (hT : T.IsThetaTransformation Ω W κ) (h : CellAssignment Ω) (hM : M ≠ 0) (h₂ : Even M) (b : LayeredIndex (Fin g) M) :
    ∃ a : LayeredIndex (Fin g) M, ‖thetaChar Ω (point2 a)‖ = ‖κ‖ * ‖thetaChar W (point2 b)‖ := by
  have h1 : CongruentModLattice 2 (point2 b - scaledShiftPoint 2 T.cellsFromWires) (point2 b) := CongruentModLattice.symm ⟨T.cellsFromWires, sub_sub_cancel _ _⟩
  obtain ⟨l, hl⟩ := reduces_to_zero_iff.1 ((h1.of_level_two_of_even h₂ hM).trans (by simpa using add_torsion_point_reduces_to 0 b))
  obtain ⟨l', hl'⟩ := T.forwardMap l
  have h2 : CongruentModLattice M (T.map.symm (point2 b - scaledShiftPoint 2 T.cellsFromWires)) 0 :=
    reduces_to_zero_iff.2 ⟨l', by rw [hl, scaledShiftPoint, scaledShiftPoint, map_smul, hl']⟩
  obtain ⟨a, ha⟩ := h2.exists_point_of_nested_bound hM
  obtain ⟨η, hη, -, e⟩ := ha.exists_unit_phase_mul_jets theta_first_jet_translation_law
  have e' := congrArg norm (e Ω h none)
  rw [jets_none_eq_theta h.1, jets_none_eq_theta h.1, norm_mul, hη, one_mul, zero_add] at e'
  refine ⟨a, e'.symm.trans ?_⟩
  rw [hT.2.2, translateWitt, T.map.apply_symm_apply, sub_add_cancel, norm_mul, norm_mul, ofReal_one, one_mul,
    norm_ex_real_eq_one, one_mul]

private theorem partial_inversion_imag_eq (h : CellAssignment Ω) (i : Fin g) : ((partialInversion i Ω).map im).map ofReal =
    partialInversionLinearMap i Ω * ((Ω.map im).map ofReal * (partialInversionLinearMap i Ω)ᴴ) := by
  have left : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (partialInversionLinearMap i Ω * Z) j k =
      if j = i then Z i k / Ω i i else Z j k - Ω j i * Z i k / Ω i i := fun Z j k =>
    partialInversionLinearMap_mulVec i Ω (fun l => Z l k) j
  have right : ∀ (Z : Matrix (Fin g) (Fin g) ℂ) j k, (Z * (partialInversionLinearMap i Ω)ᴴ) j k = if k = i then
      Z j i / starRingEnd ℂ (Ω i i) else Z j k - starRingEnd ℂ (Ω k i) * Z j i / starRingEnd ℂ (Ω i i) :=
    fun Z j k => by
      rw [← conjTranspose_conjTranspose Z, ← conjTranspose_mul, conjTranspose_apply, left]
      split_ifs <;> simp
  have hτ := diag_ne_zero h i
  have hτ' : starRingEnd ℂ (Ω i i) ≠ 0 := (_root_.map_ne_zero _).2 hτ
  ext j k
  rw [left, right, right]
  by_cases hj : j = i <;> by_cases hk : k = i <;>
    simp only [partialInversion, hj, hk, map_apply, of_apply, im_eq_sub_conj, ite_true, ite_false, map_div₀, map_sub,
      map_mul, map_neg, map_one, h.1.apply i] <;> field_simp <;> ring

private theorem det_imag_partial_inversion (h : CellAssignment Ω) (i : Fin g) :
    ((partialInversion i Ω).map im).det = (Ω.map im).det / ‖Ω i i‖ ^ 2 := by
  have cast : ∀ Y : Matrix (Fin g) (Fin g) ℝ, (Y.map ofReal).det = (Y.det : ℂ) := fun Y =>
    (ofRealHom.map_det Y).symm
  have := congrArg det (partial_inversion_imag_eq h i)
  rw [det_mul, det_mul, det_conjTranspose, det_partialInversionLinearMap, cast, cast] at this
  refine ofReal_injective (this.trans ?_)
  rw [ofReal_div, ofReal_pow, ← mul_conj']
  simp only [one_div, star_inv₀, RCLike.star_def]
  ring

private theorem det_imag_unimodular_conj {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    (((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im).det = (Ω.map im).det := by
  have e : ((U.map ((↑) : ℤ → ℂ))ᵀ * Ω * U.map ((↑) : ℤ → ℂ)).map im = (U.map ((↑) : ℤ → ℝ))ᵀ * Ω.map im * U.map (↑) := by
    ext j k
    simp [mul_apply, im_sum, re_sum]
  have d : (U.map ((↑) : ℤ → ℝ)).det = (U.det : ℝ) := ((Int.castRingHom ℝ).map_det U).symm
  rw [e, det_mul, det_mul, det_transpose, d]
  rcases Int.isUnit_iff.1 hU with k | k <;> simp [k]

theorem ForwardStep.exists_thetaChar_norm_invariant {W : Matrix (Fin g) (Fin g) ℂ} (s : ForwardStep Ω W) (h : CellAssignment Ω) (hM : M ≠ 0) (h₂ : Even M)
    (b : LayeredIndex (Fin g) M) : ∃ a : LayeredIndex (Fin g) M,
      ‖thetaChar W (point2 b)‖ ^ 4 * (W.map im).det = ‖thetaChar Ω (point2 a)‖ ^ 4 * (Ω.map im).det := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_translate hS
    obtain ⟨a, ha⟩ := (hT Ω h).exists_theta_norm_eq_scaled h hM h₂ b
    have e : (Ω + S.map ((↑) : ℤ → ℂ)).map im = Ω.map im := by
      ext j k
      simp
    exact ⟨a, by rw [ha, e, norm_one, one_mul]⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_congr hU
    obtain ⟨a, ha⟩ := (hT Ω h).exists_theta_norm_eq_scaled h hM h₂ b
    exact ⟨a, by rw [ha, det_imag_unimodular_conj hU, norm_one, one_mul]⟩
  | invert i =>
    obtain ⟨a, ha⟩ := (isThetaTransformation_partialInversion h i).exists_theta_norm_eq_scaled h hM h₂ b
    have h1 : ‖(-I * Ω i i) ^ (1 / 2 : ℂ)‖ ^ 4 = ‖Ω i i‖ ^ 2 := by
      rw [show 4 = 2 * 2 from rfl, pow_mul, ← norm_pow, one_div, cpow_ofNat_inv_pow]
      simp
    exact ⟨a, by rw [ha, det_imag_partial_inversion h, mul_pow, norm_div, div_pow, h1, norm_one]; ring⟩

theorem IsSiegelReduced3.det_imag_lower_bound (h : IsSiegelReduced3 Ω) : (1 / (2 * (g + 1).factorial) : ℝ) ^ g ≤ (Ω.map im).det := by
  have hY := h.siegelProof.2.isHermitian
  rw [hY.det_eq_prod_eigenvalues]
  have key : ∀ i, (1 / (2 * (g + 1).factorial) : ℝ) ≤ hY.eigenvalues i := fun i => by
    have h1 := h.four_point_height_bound (hY.eigenvectorBasis i).ofLp
    have h2 : ∑ j, (hY.eigenvectorBasis i).ofLp j ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, hY.eigenvectorBasis.orthonormal.1 i, one_pow]
    have h3 : imaginaryQuadForm Ω (hY.eigenvectorBasis i).ofLp = hY.eigenvalues i := (hY.eigenvalues_eq i).symm
    rw [h2, h3] at h1
    rw [div_le_iff₀' (by positivity)]
    exact_mod_cast h1
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by positivity) fun i _ => key i

theorem theta_sup_det_lower_bound (hM : reductionConstant g ≤ M) (h₂ : Even M) (h : sourceSiegel Ω) :
    (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ (⨆ c, ‖thetaConstant M Ω c‖) ^ 4 * (Ω.map im).det := by
  have hMNe : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hM).ne'
  obtain ⟨W, hW, c⟩ := exists_reduced_reachable (Ω := Ω) h
  have key : CellAssignment Ω → ∃ a : LayeredIndex (Fin g) M,
      (1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g : ℝ) ≤ ‖thetaChar Ω (point2 a)‖ ^ 4 * (Ω.map im).det := by
    clear h
    induction c using Relation.ReflTransGen.head_induction_on with
    | refl =>
      obtain ⟨b, hb⟩ := hW.exists_char_theta_norm_ge_half hM
      refine fun _ => ⟨b, mul_le_mul ?_ hW.det_imag_lower_bound (by positivity) (by positivity)⟩
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)
    | head s _ ih =>
      intro k
      obtain ⟨b, hb⟩ := ih (s.siegelProof k)
      obtain ⟨a, ha⟩ := s.exists_thetaChar_norm_invariant k hMNe h₂ b
      exact ⟨a, ha ▸ hb⟩
  obtain ⟨a, ha⟩ := key h
  have hNormOne : ‖thetaCharacteristicPhase a‖ = 1 :=
    norm_eq_one_of_pow_eq_one (theta_phase_pow_eq_one2 a) (mul_ne_zero two_ne_zero (pow_ne_zero _ hMNe))
  have hle : ‖thetaChar Ω (point2 a)‖ ≤ ⨆ c, ‖thetaConstant M Ω c‖ := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove a)
    rw [theta_constant_eq_phase_mul_char h.1, norm_mul, hNormOne, one_mul]
  exact ha.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 4) h.2.det_pos.le)

end PeriodLatticeRealization
