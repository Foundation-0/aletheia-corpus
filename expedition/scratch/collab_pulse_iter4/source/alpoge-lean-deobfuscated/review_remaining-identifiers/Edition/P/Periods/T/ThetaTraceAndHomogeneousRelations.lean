/- Reading edition
Uses proportional theta traces to construct a symplectic change of variables and shows
that matching projective theta constants give identical homogeneous vanishing relations.
-/

import P.Periods.T.ThetaIdealConjugationAndRationality
import P.Periods.T.ThetaProportionalityAndPeriodMatrices
import P.Periods.T.ThetaSeriesRatiosSeparatePoints

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix ArithmeticCore.AbelianHeights2 MvPolynomial

variable {g M k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

open private sym_eq_of_proportional_theta from P.Periods.T.ThetaProportionalityAndPeriodMatrices
open private thetaValue_torsion_eq_smul_of_thetaNull_eq from P.Periods.T.ThetaValuesDeterminePeriodLattices

section
variable {S : V (Fin g) →ₗ[ℝ] V (Fin g)} (hs : ∀ a b, sym (S a) (S b) = sym a b) {t : V (Fin g)}
  {m : (Fin g → ℤ) × (Fin g → ℤ)} (ht : S t = t + (2 : ℝ) • localShiftPoint m)
include hs ht

private theorem translate_theta_char_of_proportional (h : CellAssignment Ω') {c : ℂ} (k : ∀ a, thetaChar Ω' (S a) = c * thetaChar Ω a) (a : V (Fin g)) :
    translateWitt 1 t (thetaChar Ω') (S a) = c * ex (sym (S t) t) * translateWitt 1 t (thetaChar Ω) a := by
  have e₁ := jets_translate_lattice (Ω := Ω') (S a + t) ((2 : ℤ) • m) none
  rw [jets_none_eq_theta h.1, jets_none_eq_theta h.1, latticePoint_zsmul, Int.cast_ofNat, add_assoc (S a), ← ht, ← map_add, k] at e₁
  have e₂ := hs t a
  rw [translateWitt, translateWitt, mul_comm c, mul_assoc, mul_left_comm c, e₁, ← mul_assoc, ← mul_assoc, ← ex_add, ← ex_add]
  congr 1
  refine ex_eq_of_sub_even (-(2 * (m.1 ⬝ᵥ m.2))) ?_
  rw [ht] at e₂ ⊢
  simp only [sym_add_left, sym_smul_left, sym_smul_right, sym_self, sym_antisymm (a := localShiftPoint m), Prod.smul_fst, Prod.smul_snd,
    smul_dotProduct, dotProduct_smul, smul_eq_mul] at e₂ ⊢
  rw [← e₂]
  push_cast
  ring

private theorem sym_phase_eq_of_half_lattice_shift {e : V (Fin g)} {u v : (Fin g → ℤ) × (Fin g → ℤ)} (hu : e = (2 : ℝ)⁻¹ • localShiftPoint u)
    (he : S e = e + (4 : ℝ) • localShiftPoint v) : ex (sym (S (t + e)) (t + e)) = ex (sym (S t) t) := by
  have e₁ := hs t e
  have key : sym (S (t + e)) (t + e) = sym (S t) t +
      2 * (sym (localShiftPoint m) (localShiftPoint u) + 4 * sym (localShiftPoint m) (localShiftPoint v) + sym (localShiftPoint v) (localShiftPoint u)) := by
    rw [map_add]
    rw [he, ht, hu] at e₁ ⊢
    simp only [sym_add_left, sym_add_right, sym_smul_left, sym_smul_right, sym_self, sym_antisymm (b := t) (a := localShiftPoint _)]
      at e₁ ⊢
    linarith
  simp only [sym_latticePoint] at key
  exact ex_eq_of_sub_even _ (by exact_mod_cast congrArg Complex.ofReal key)

end

private theorem exists_symplectic_map_of_theta_trace {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0)
    (hM : twiceFactorialPeriodBound g ∣ M) (h : CellAssignment Ω') {κ : ℂ} (e : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') :
    ∃ (S : V (Fin g) ≃ₗ[ℝ] V (Fin g)) (N : Matrix (Fin g) (Fin g) ℂ), (∀ a, remaining_condition Ω' (S a) = N *ᵥ remaining_condition z.Ω a) ∧
      (∀ a b, sym (S a) (S b) = sym a b) ∧ ∀ l, ∃ m, S (scaledShiftPoint M l) = scaledShiftPoint M l + (2 : ℝ) • localShiftPoint m := by
  obtain ⟨T, -, hWitness⟩ := exists_lattice_equiv_of_thetaNull_proportional z M₀ hM h e
  obtain ⟨P, hP⟩ := z.siegelProof.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := h.exists_differential_equiv_rat
  let S : V (Fin g) ≃ₗ[ℝ] V (Fin g) := P.toLinearEquiv ≪≫ₗ T.restrictScalars ℝ ≪≫ₗ P'.symm.toLinearEquiv
  have hS (a) : remaining_condition Ω' (S a) = T (remaining_condition z.Ω a) := by
    rw [← hP, ← hP']
    exact P'.apply_symm_apply _
  have cone (a) : ∃ c : ℂ, scaledTranslatedThetaChar 2 z.Ω a = c • scaledTranslatedThetaChar 2 Ω' (S a) := by
    obtain ⟨c, hc⟩ := hWitness (remaining_condition z.Ω a)
    rw [z.siegelProof.shifted_eq_exp_smul, h.shifted_eq_exp_smul, hS, hc, smul_smul]
    exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (ex_ne_zero _)]⟩
  have hThetaHalf {W : Matrix (Fin g) (Fin g) ℂ} (hW : CellAssignment W) (a) : scaledTranslatedThetaChar 2 W ((2 : ℝ)⁻¹ • a) = trivialAbelianVariety 2 W a := funext fun b => by
    rw [theta_const_eq_translate hW, Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  have fix (l) : ∃ m, S (scaledShiftPoint M l) = scaledShiftPoint M l + (2 : ℝ) • localShiftPoint m := by
    obtain ⟨c, hc⟩ := cone ((2 : ℝ)⁻¹ • scaledShiftPoint M l)
    rw [map_smul, hThetaHalf z.siegelProof, hThetaHalf h] at hc
    have c₀ : c ≠ 0 := fun q => trivialAbelianVariety_ne_zero z.siegelProof even_two two_ne_zero _ (by rw [hc, q, zero_smul])
    rw [thetaValue_torsion_eq_smul_of_thetaNull_eq z.siegelProof h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) e, eq_comm, ← eq_inv_smul_iff₀ c₀,
      smul_smul] at hc
    exact (sub_eq_level_smul_of_proportional h two_ne_zero even_two hc).imp fun m hm => by simpa using eq_add_of_sub_eq' hm
  have form := sym_eq_of_proportional_theta z.siegelProof h S.toLinearMap.toContinuousLinearMap (fun l => by
    obtain ⟨m, hm⟩ := fix ((M : ℤ) • l)
    rw [scaledShiftPoint, latticePoint_zsmul, Int.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)] at hm
    exact ⟨l + (2 : ℤ) • m, by rw [latticePoint_add, latticePoint_zsmul, Int.cast_ofNat, ← hm]; rfl⟩) cone
  let B := LinearMap.mk₂ ℝ (fun a b => sym (S a) (S b) - sym a b)
    (fun _ _ _ => by simp only [map_add, sym_add_left]; ring) (fun _ _ _ => by simp [sym_smul_left, mul_sub])
    (fun _ _ _ => by simp only [map_add, sym_add_right]; ring) fun _ _ _ => by simp [sym_smul_right, mul_sub]
  refine ⟨S, LinearMap.toMatrix' T.toLinearMap, fun a => by rw [hS, LinearMap.toMatrix'_mulVec]; rfl, fun a b => ?_, fix⟩
  exact sub_eq_zero.1 (LinearMap.congr_fun (linearMap_eq_zero_of_lattice (N := B.flip b) fun l =>
    LinearMap.congr_fun (linearMap_eq_zero_of_lattice (N := B (localShiftPoint l)) fun l' => sub_eq_zero.2 (form l l')) b) a)

theorem exists_equiv_of_thetaNull_proportional {L : Type} [Field L] [NumberField L] (z : AlgebraicThetaPoint g M L) (M₀ : M ≠ 0) (h₄ : 4 ∣ M)
    (hM : twiceFactorialPeriodBound g ∣ M) (h : CellAssignment Ω') {κ : ℂ} (e : thetaNullValue M z.Ω = κ • thetaNullValue M Ω') :
    ∃ T : V (Fin g) ≃ V (Fin g), ∀ a, trivialAbelianVariety M z.Ω a = κ • trivialAbelianVariety M Ω' (T a) := by
  obtain ⟨S, N, hN, hs, fix⟩ := exists_symplectic_map_of_theta_trace z M₀ hM h e
  obtain ⟨j, hj⟩ := h₄
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨c, -, hc, -⟩ := z.siegelProof.exists_scalar_transform h S.toLinearMap N hN hs fun l => by
    simpa only [scaledShiftPoint, latticePoint_zsmul, Int.cast_natCast, inv_smul_smul₀ M₁, LinearEquiv.coe_coe] using fix ((M : ℤ) • l)
  have hThetaEq16 := (z.siegelProof.thetaTorsion_zero_eq_smul_iff h M₀ κ).1 (funext fun b => by
    simpa [Transcendence.K.scaledTranslatedThetaChar, translateWitt, sym, ex_zero, thetaNullValue] using congrFun e b)
  have one (l) : κ * (c * ex (sym (S (scaledShiftPoint M l)) (scaledShiftPoint M l))) = 1 := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero z.siegelProof even_two two_ne_zero (scaledShiftPoint M l))
    rw [theta_const_eq_translate z.siegelProof, translateWitt] at hb
    replace hb := right_ne_zero_of_mul hb
    have hVecEq : point2 b = (2 * j : ℝ) • scaledShiftPoint M (up b) := by
      rw [torsionPoint_eq_inv_smul, scaledShiftPoint, smul_smul]
      congr 1
      rw [eq_mul_inv_iff_mul_eq₀ M₁, hj]
      push_cast
      ring
    have sum : scaledShiftPoint M l + point2 b = scaledShiftPoint M (l + (2 * j : ℤ) • up b) := by
      rw [hVecEq, scaledShiftPoint, scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_zsmul, smul_add, smul_comm]
      norm_cast
    obtain ⟨m, hm⟩ := fix l
    obtain ⟨v, hWitness⟩ := fix (up b)
    obtain ⟨w, hw⟩ := fix (l + (2 * j : ℤ) • up b)
    have e₁ := translate_theta_char_of_proportional (S := S.toLinearMap) hs hw h hc 0
    have e₂ := sym_phase_eq_of_half_lattice_shift (S := S.toLinearMap) hs hm (torsionPoint_eq_inv_smul b) (v := (j : ℤ) • v) (by
      rw [LinearEquiv.coe_coe, hVecEq, map_smul, hWitness, latticePoint_zsmul, Int.cast_natCast]
      module)
    have e₃ : thetaChar z.Ω (scaledShiftPoint M _) = _ := hThetaEq16 (l + (2 * j : ℤ) • up b)
    simp only [map_zero, translateWitt, sym_zero_right, Complex.ofReal_zero, mul_zero, ex_zero, one_mul, zero_add] at e₁
    rw [← scaledShiftPoint, e₁, ← sum, e₂, ← mul_assoc] at e₃
    exact mul_right_cancel₀ hb (e₃.symm.trans (one_mul _).symm)
  refine ⟨S.toEquiv, fun a => funext fun b => ?_⟩
  obtain ⟨m, hm⟩ := fix (up b)
  rw [Pi.smul_apply, theta_const_eq_translate z.siegelProof, theta_const_eq_translate h, torsionPoint_eq_inv_smul, smul_eq_mul]
  exact ((congrArg (κ * ·) (translate_theta_char_of_proportional (S := S.toLinearMap) hs hm h hc a)).trans
    (by rw [← mul_assoc, LinearEquiv.coe_coe, one, one_mul]; rfl)).symm

theorem theta_vanishing_iff_of_same_constants {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {y : ThetaCharacteristic g M → L}
    (M₀ : M ≠ 0) (h₄ : 4 ∣ M) (hM : twiceFactorialPeriodBound g ∣ M) (root : ∃ ζ, i ζ = ex (1 / M ^ 2)) (h : CellAssignment Ω) (h' : CellAssignment Ω')
    (hy : LatticeDescription i y (thetaConstant M Ω)) (hy' : LatticeDescription i y (thetaConstant M Ω'))
    {G : MvPolynomial (ThetaCharacteristic g M) ℂ} (hG : G.IsHomogeneous k) :
    (∀ z, eval (thetaSeries M Ω z) G = 0) ↔ ∀ z, eval (thetaSeries M Ω' z) G = 0 := by
  have M₁ : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  obtain ⟨ζ, hζ⟩ := root
  have phase (b : LayeredIndex (Fin g) M) : i (ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) = thetaCharacteristicPhase b := by
    rw [map_pow, hζ, thetaCharacteristicPhase, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    simp only [dotProduct, hcLe2, point2]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  have null {W : Matrix (Fin g) (Fin g) ℂ} (hW : CellAssignment W) {κ : ℂ} (e : thetaConstant M W = κ • (i ∘ y)) :
      thetaNullValue M W = κ • (i ∘ fun b => y b / ζ ^ ∑ j, (b.1 j : ℕ) * (b.2 j : ℕ)) := funext fun b => by
    have e₁ := congrFun e b
    rw [theta_constant_eq_phase_mul_char hW.1] at e₁
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_div₀, phase] at e₁ ⊢
    rw [← mul_div_assoc, ← e₁, thetaNullValue, mul_div_cancel_left₀ _ (show thetaCharacteristicPhase b ≠ 0 from ex_ne_zero _)]
  obtain ⟨κ, hKappaNe, e⟩ := hy
  obtain ⟨κ', hKappaPrimeNe, e'⟩ := hy'
  have hThetaEq16 : thetaNullValue M Ω = (κ / κ') • thetaNullValue M Ω' := by rw [null h e, null h' e', smul_smul, div_mul_cancel₀ _ hKappaPrimeNe]
  obtain ⟨T, hT⟩ := exists_equiv_of_thetaNull_proportional ⟨Ω, i, _, h, ⟨ζ, hζ⟩, κ, hKappaNe, null h e⟩ M₀ h₄ hM h' hThetaEq16
  have key (a) : eval (thetaSeries M Ω (remaining_condition Ω a)) G = 0 ↔ eval (thetaSeries M Ω' (remaining_condition Ω' (T a))) G = 0 := by
    obtain ⟨d, d₀, hd⟩ := exists_common_theta_series_factor (M := M) h a
    obtain ⟨d', d₀', hd'⟩ := exists_common_theta_series_factor (M := M) h' (T a)
    have e₁ : thetaSeries M Ω (remaining_condition Ω a) = (d * (κ / κ') / d') • thetaSeries M Ω' (remaining_condition Ω' (T a)) := funext fun b => by
      rw [Pi.smul_apply, hd, hd', show trivialAbelianVariety M Ω a b = _ from congrFun (hT a) b, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp
    rw [e₁, eval_smul_of_isHomogeneous hG,
      mul_eq_zero_iff_left (pow_ne_zero _ (div_ne_zero (mul_ne_zero d₀ (div_ne_zero hKappaNe hKappaPrimeNe)) d₀'))]
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨P', hP'⟩ := h'.exists_differential_equiv_rat
  exact (hP ▸ P.surjective).forall.trans ((forall_congr' key).trans
    (((hP' ▸ P'.surjective).comp T.surjective).forall (p := fun z => eval (thetaSeries M Ω' z) G = 0)).symm)

end PeriodLatticeRealization
