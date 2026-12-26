/- Reading edition
Constructs compatible theta changes from lattice-preserving symplectic maps and composes
them along sequences of period matrix transformations at nonzero even levels.
-/

import P.Periods.T.TransformationLawsForThetaJets
import P.Periods.F.ForwardThetaTransformationsAndJets
import P.Periods.T.ThetaStageSlotEstimates

namespace PeriodLatticeRealization

open Transcendence.K Matrix Complex ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem ShiftCompatibleCorrespondence.exists_shift_transform (T : ShiftCompatibleCorrespondence (Fin g)) : ∃ γ : ThetaCharTransformation (Fin g),
    (∀ a, γ.map a = T.map a + scaledShiftPoint 2 T.cellsFromWires) ∧ ∀ a, γ.phase a = ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (scaledShiftPoint n l) = scaledShiftPoint n l' := fun n l =>
    (T.inverseMap l).imp fun l' e => by rw [scaledShiftPoint, scaledShiftPoint, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (scaledShiftPoint 2 T.cellsFromWires)),
    fun a => ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map a)), fun n a a' => ?_, ⟨T.cellsFromWires, by simp⟩,
    fun a => norm_ex_real_eq_one _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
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

theorem index_eq_of_reduces_to_mod_one {b b' : LayeredIndex (Fin g) M} (h : CongruentModLattice 1 (point2 b) (point2 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [point2, scaledShiftPoint, localShiftPoint] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [point2, scaledShiftPoint, localShiftPoint] using congrFun (congrArg Prod.snd hl) i))

theorem phase_pow_eq_one2 (hM : M ≠ 0) (b : LayeredIndex (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (point2 b) (localShiftPoint l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [PiIExponential.torsionPoint_eq_inv_smul, PiIExponential.sym_smul_left, PiIExponential.sym_latticePoint]
  generalize (PiIExponential.up b).1 ⬝ᵥ l.2 - (PiIExponential.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem ShiftCompatibleCorrespondence.exists_affine_compatible_system (T : ShiftCompatibleCorrespondence (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : CharacteristicPermutation g M, ∀ Ω W κ, CellAssignment Ω → CellAssignment W → T.IsThetaTransformation Ω W κ → s.AffineCompatible Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.exists_shift_transform
  have h₁ (b : LayeredIndex (Fin g) M) : ∃ (b' : LayeredIndex (Fin g) M) (l : _), γ.map (point2 b) = point2 b' + localShiftPoint l := by
    obtain ⟨b', l, e⟩ := (((γ.reducesTo_map M _ _).2 (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)).trans
      (γ.map_zero.of_level_two_of_even h₂ hM)).exists_point_of_nested_bound hM
    exact ⟨b', l, by simpa [scaledShiftPoint, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : CongruentModLattice 1 (γ.map (point2 b)) (point2 (σ b)) := ⟨l b, by simp [hσ, scaledShiftPoint]⟩
  have h₄ (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ≠ 0 := PiIExponential.ex_ne_zero _
  refine ⟨⟨σ, fun b => thetaCharacteristicPhase b * γ.phase (point2 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (point2 (σ b)) (localShiftPoint (l b))) /
    thetaCharacteristicPhase (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ hPos22 hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)
    exact ⟨b', index_eq_of_reduces_to_mod_one ((h₃ b').symm.trans e)⟩
  · have k (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, theta_phase_pow_eq_one2, one_pow]
    have k' : γ.phase (point2 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PiIExponential.torsionPoint_eq_inv_smul, ← scaledShiftPoint, γ.hPhasePow M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, phase_pow_eq_one2 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.reducesTo_map 4 _ _).1 (hq.trans (γ.map_zero.of_level_two_of_even (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ((γ.reducesTo_map 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.exists_quadraticThetaJet_transformation hPos22 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, CharacteristicPermutation.null, theta_constant_eq_phase_mul_char hPos22.1, theta_constant_eq_phase_mul_char hW.1,
      h.2.2, translateWitt, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← quadratic_jet_none_eq_theta_char hW.1, quadratic_jet_add_lattice, quadratic_jet_none_eq_theta_char hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => quadraticThetaJet Ω (point2 (f i)) j) = of (fun i j => (κ * (γ.phase (point2 (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (point2 (σ (f i))) (localShiftPoint (l (f i)))))) *
          ((of fun i j => quadraticThetaJet W (point2 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, quadratic_jet_add_lattice,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, thetaCharacteristicPhase (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, CharacteristicPermutation.tripleForm, frame_det_eq_phase_prod_mul_jet_det hPos22, frame_det_eq_phase_prod_mul_jet_det hW, quadraticThetaJetDeterminant, e, det_mul_column,
      det_mul, quadraticThetaJetDeterminant, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, card_symmetricIndex, Function.comp_apply, thetaFrameExponent]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem CharacteristicPermutation.exists_identity_change : ∃ s : CharacteristicPermutation g M, s.IsBiTotal ∧ ∀ Ω, s.null Ω = thetaConstant M Ω ∧
    s.tripleForm Ω = fun f => thetaFrameDeterminant M Ω f ^ 4 := by
  let s : CharacteristicPermutation g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = thetaConstant M Ω ∧ s.tripleForm Ω = fun f => thetaFrameDeterminant M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [CharacteristicPermutation.tripleForm, s]⟩
  have k (Ω) : s.AffineCompatible Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω hPos22 => ⟨Ω, hPos22, k Ω⟩, fun Ω hPos22 => ⟨Ω, hPos22, k Ω⟩⟩, h⟩

theorem CharacteristicPermutation.exists_composite_change (r s : CharacteristicPermutation g M) :
    ∃ u : CharacteristicPermutation g M, ∀ Ω W Z, r.AffineCompatible Ω W → s.AffineCompatible W Z → u.AffineCompatible Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.hPhasePow, s.hPhasePow, one_mul], fun χ h => s.rowSupportSize _ (r.rowSupportSize χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, CharacteristicPermutation.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, CharacteristicPermutation.tripleForm, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem ForwardStep.exists_correspondence {W : Matrix (Fin g) (Fin g) ℂ} (s : ForwardStep Ω W) :
    ∃ (T : ShiftCompatibleCorrespondence (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, CellAssignment Z → CellAssignment (f Z) ∧ (∃ Y, CellAssignment Y ∧ f Y = Z) ∧ ∃ κ, T.IsThetaTransformation Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_translate hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨siegel_add_intSymm k hS, exists_siegel_add_intSymm_eq k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := exists_thetaTransformation_congr hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨siegel_congr k hU, exists_siegel_congr_eq k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, partialInversion i, rfl, fun Z k =>
      ⟨siegel_partialInversion k i, partialInversion_surjective k i, _, isThetaTransformation_partialInversion k i⟩⟩

theorem exists_affine_compatible_system (hM : M ≠ 0) (h₂ : Even M) (h : CellAssignment Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen ForwardStep Ω W) : ∃ s : CharacteristicPermutation g M, s.IsBiTotal ∧ s.AffineCompatible Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := CharacteristicPermutation.exists_identity_change (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.exists_correspondence
    obtain ⟨s, hs⟩ := T.exists_affine_compatible_system hM h₂
    have k (Z) (hDataZ : CellAssignment Z) : s.AffineCompatible Z (f Z) := (hf Z hDataZ).2.2.elim fun κ => hs _ _ κ hDataZ (hf Z hDataZ).1
    obtain ⟨u, hu⟩ := r.exists_composite_change s
    refine ⟨u, ⟨fun X hX => ?_, fun Z hDataZ => ?_⟩, hu _ _ _ r₂ (k _ (siegel_of_reflTransGen c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z hDataZ).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end PeriodLatticeRealization
