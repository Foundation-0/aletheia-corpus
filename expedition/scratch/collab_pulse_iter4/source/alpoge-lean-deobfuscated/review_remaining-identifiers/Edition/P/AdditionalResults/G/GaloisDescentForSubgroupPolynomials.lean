/- Reading edition
Assuming frame additivity, shows that automorphisms fixing the frame roots permute nonzero
subgroup points and fix polynomial coefficients, yielding descent to the two-torsion
splitting field.
-/

import Mathlib
import P.AdditionalResults.L.LegendreFramesAndArithmeticBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.F.SubgroupDescent

open Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

def FrameModelAdditivity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (fr : Frame W)
    (P Q : CoordinateFamily W), fr.point2 (P + Q) = fr.point2 P + fr.point2 Q

variable {K : Type} [Field K] [CharZero K]

local notation "baseFieldClosure" => AlgebraicClosure K

theorem cellSide_map {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) :
    (legendreCurveAt l).toAffine.map (σ : baseFieldClosure →+* baseFieldClosure) = legendreCurveAt l := by
  ext <;> simp [legendreCurveAt, legendreA2Coeff, hl]

theorem nonsingular_conj_iff {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) (x y : baseFieldClosure) :
    (legendreCurveAt l).toAffine.Nonsingular (σ x) (σ y) ↔ (legendreCurveAt l).toAffine.Nonsingular x y := by
  have := map_nonsingular (legendreCurveAt l).toAffine (f := (σ : baseFieldClosure →+* baseFieldClosure)) σ.injective x y
  rw [cellSide_map σ hl] at this
  exact this

def conj {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) :
    (legendreCurveAt l).toAffine.Point → (legendreCurveAt l).toAffine.Point
  | .zero => 0
  | .some x y h => .some (σ x) (σ y) ((nonsingular_conj_iff σ hl x y).2 h)

theorem conj_zero {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) : conj σ hl 0 = 0 := rfl

theorem symm_fixes_lambda {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) : σ.symm l = l := by
  rw [AlgEquiv.symm_apply_eq]; exact hl.symm

theorem conj_conj_symm {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) (Q : (legendreCurveAt l).toAffine.Point) :
    conj σ hl (conj σ.symm (symm_fixes_lambda σ hl) Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem conj_symm_conj {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) (Q : (legendreCurveAt l).toAffine.Point) :
    conj σ.symm (symm_fixes_lambda σ hl) (conj σ hl Q) = Q := by
  cases Q with
  | zero => rfl
  | some x y h => simp [conj]

theorem point_coordinate_conj {l : baseFieldClosure} (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (hl : σ l = l) (Q : (legendreCurveAt l).toAffine.Point) :
    pointX2 (conj σ hl Q) = σ (pointX2 Q) := by
  cases Q with
  | zero => simp [conj, pointX2]
  | some x y h => rfl


variable {W : WeierstrassCurve K}

theorem fixes_lambda_of_fixes_roots (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.lam = fr.lam := by
  simp [Frame.lam, map_div₀, he]

theorem diff_ne_zero (fr : Frame W) : fr.logDeriv2 ≠ 0 := by
  intro h
  have hFrameEq : fr.e 1 = fr.e 0 := sub_eq_zero.1 h
  exact absurd (fr.inj hFrameEq) (by decide)

theorem s_ne_zero2 (fr : Frame W) : fr.s ≠ 0 := by
  intro h
  have := fr.sq
  rw [h] at this
  exact diff_ne_zero fr (by rw [Frame.logDeriv2, ← this]; ring)

theorem map_scale_eq_self_or_neg (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    σ fr.s = fr.s ∨ σ fr.s = -fr.s := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, fr.sq, map_sub, he, he]

theorem map_frame_x (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) (x : baseFieldClosure) :
    σ (fr.X x) = fr.X (σ x) := by
  simp [Frame.X, Frame.logDeriv2, map_div₀, he]

theorem map_frame_y_of_scale_fixed (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = fr.s) (x y : baseFieldClosure) : σ (fr.Y x y) = fr.Y (σ x) (σ y) := by
  simp [Frame.Y, Frame.logDeriv2, map_div₀, map_ofNat, he, hs]

theorem map_frame_y_of_scale_neg (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i)
    (hs : σ fr.s = -fr.s) (x y : baseFieldClosure) : σ (fr.Y x y) = -fr.Y (σ x) (σ y) := by
  have hom : σ fr.logDeriv2 = fr.logDeriv2 := by simp [Frame.logDeriv2, he]
  rw [Frame.Y, Frame.Y, map_div₀, map_mul, hs, hom, mul_neg, div_neg]
  congr 2
  simp [map_ofNat, map_div₀]

theorem galois_action_some (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (x y : baseFieldClosure) (h : (W.toAffine⁄baseFieldClosure).Nonsingular x y) :
    ∃ h' : (W.toAffine⁄baseFieldClosure).Nonsingular (σ x) (σ y), galoisPointMap W σ (.some x y h) = .some (σ x) (σ y) h' :=
  ⟨_, Point.map_some (σ : baseFieldClosure →ₐ[K] baseFieldClosure) h⟩

theorem nonsingular_neg_y_iff (l : baseFieldClosure) (a b : baseFieldClosure) :
    (legendreCurveAt l).toAffine.Nonsingular a (-b) ↔ (legendreCurveAt l).toAffine.Nonsingular a b := by
  rw [← nonsingular_neg a b]
  simp [negY, legendreCurveAt]

theorem conj_pointToModel_eq_or_neg (fr : Frame W) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) (R : CoordinateFamily W) :
    conj σ (fixes_lambda_of_fixes_roots fr σ he) (fr.point2 R) = fr.point2 (galoisPointMap W σ R) ∨
      conj σ (fixes_lambda_of_fixes_roots fr σ he) (fr.point2 R) = -fr.point2 (galoisPointMap W σ R) := by
  cases R with
  | zero =>
    left
    change conj σ _ (fr.point2 0) = fr.point2 (galoisPointMap W σ 0)
    rw [map_zero]
    rfl
  | some x y h =>
    obtain ⟨h', hg⟩ := galois_action_some σ x y h
    rw [hg]
    rcases map_scale_eq_self_or_neg fr σ he with hs | hs
    · left
      simp only [Frame.point2]
      by_cases hN : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← map_frame_x fr σ he, ← map_frame_y_of_scale_fixed fr σ he hs]
          exact (nonsingular_conj_iff σ (fixes_lambda_of_fixes_roots fr σ he) _ _).2 hN
        rw [dif_pos hN, dif_pos hN']
        simp [conj, map_frame_x fr σ he, map_frame_y_of_scale_fixed fr σ he hs]
      · have hN' : ¬ (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          rw [← map_frame_x fr σ he, ← map_frame_y_of_scale_fixed fr σ he hs, nonsingular_conj_iff σ (fixes_lambda_of_fixes_roots fr σ he)]
          exact hN
        rw [dif_neg hN, dif_neg hN']
        rfl
    · right
      simp only [Frame.point2]
      by_cases hN : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X x) (fr.Y x y)
      · have hN' : (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          have := (nonsingular_conj_iff σ (fixes_lambda_of_fixes_roots fr σ he) _ _).2 hN
          rw [map_frame_x fr σ he, map_frame_y_of_scale_neg fr σ he hs] at this
          exact (nonsingular_neg_y_iff _ _ _).1 this
        rw [dif_pos hN, dif_pos hN', Point.neg_some]
        simp [conj, map_frame_x fr σ he, map_frame_y_of_scale_neg fr σ he hs, negY, legendreCurveAt]
      · have hN' : ¬ (legendreCurveAt fr.lam).toAffine.Nonsingular (fr.X (σ x)) (fr.Y (σ x) (σ y)) := by
          intro h2
          apply hN
          rw [← nonsingular_conj_iff σ (fixes_lambda_of_fixes_roots fr σ he), map_frame_x fr σ he, map_frame_y_of_scale_neg fr σ he hs]
          exact (nonsingular_neg_y_iff _ _ _).2 h2
        rw [dif_neg hN, dif_neg hN']
        rfl

section Main

variable [NumberField K] [W.IsElliptic]

theorem point_to_model_zsmul (logHeight_add_le_add : FrameModelAdditivity) (fr : Frame W) (k : ℤ) (R : CoordinateFamily W) : fr.point2 (k • R) = k • fr.point2 R :=
  map_zsmul (AddMonoidHom.mk' fr.point2 (logHeight_add_le_add K W fr)) k R

theorem conj_maps_nonzero_subgroup (logHeight_add_le_add : FrameModelAdditivity) {N : ℕ} {T : CoordinateFamily W} (hS : AdmissibleSetup W N T) (fr : Frame W) (n : ℕ)
    (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.MapsTo (conj σ (fixes_lambda_of_fixes_roots fr σ he)) (nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n))
      (nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n)) := by
  intro Q hQ
  obtain ⟨hQLeft, hQRight⟩ := hQ
  refine ⟨?_, ?_⟩
  · obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hQLeft
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (hS.2.2 σ)
    have hσ : galoisPointMap W σ (k • ((N / n) • T)) = (k * m) • ((N / n) • T) := by
      rw [map_zsmul, map_nsmul, ← hm, mul_smul, smul_comm (N / n) m T]
    rw [← point_to_model_zsmul logHeight_add_le_add fr k]
    rcases conj_pointToModel_eq_or_neg fr σ he (k • ((N / n) • T)) with h | h
    · rw [h, hσ, point_to_model_zsmul logHeight_add_le_add fr]
      exact AddSubgroup.zsmul_mem_zmultiples _ _
    · rw [h, hσ, point_to_model_zsmul logHeight_add_le_add fr]
      exact neg_mem (AddSubgroup.zsmul_mem_zmultiples _ _)
  · intro h0
    apply hQRight
    rw [Set.mem_singleton_iff] at h0 ⊢
    rw [← conj_symm_conj σ (fixes_lambda_of_fixes_roots fr σ he) Q, h0]
    rfl

theorem conj_bij_on_nonzero_subgroup (logHeight_add_le_add : FrameModelAdditivity) {N : ℕ} {T : CoordinateFamily W} (hS : AdmissibleSetup W N T) (fr : Frame W) (n : ℕ)
    (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) :
    Set.BijOn (conj σ (fixes_lambda_of_fixes_roots fr σ he)) (nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n))
      (nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n)) := by
  have hSymmFixesFrame : ∀ i, σ.symm (fr.e i) = fr.e i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (he i).symm
  refine ⟨conj_maps_nonzero_subgroup logHeight_add_le_add hS fr n σ he, fun a _ b _ hab => ?_, fun Q hQ => ?_⟩
  · rw [← conj_symm_conj σ (fixes_lambda_of_fixes_roots fr σ he) a, hab, conj_symm_conj]
  · exact ⟨conj σ.symm (symm_fixes_lambda σ (fixes_lambda_of_fixes_roots fr σ he)) Q, conj_maps_nonzero_subgroup logHeight_add_le_add hS fr n σ.symm hSymmFixesFrame hQ,
      conj_conj_symm σ (fixes_lambda_of_fixes_roots fr σ he) Q⟩

theorem finite_nonzero_subgroup_points (logHeight_add_le_add : FrameModelAdditivity) {N : ℕ} {T : CoordinateFamily W} (hS : AdmissibleSetup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) : (nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n)).Finite := by
  apply Set.Finite.subset _ Set.sdiff_subset
  apply IsOfFinAddOrder.finite_zmultiples
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  refine ⟨n, Nat.pos_of_dvd_of_pos hn hS.1, ?_⟩
  have h0 : N • T = 0 := hS.2.1 ▸ addOrderOf_nsmul_eq_zero T
  rw [← natCast_zsmul, ← point_to_model_zsmul logHeight_add_le_add fr, natCast_zsmul, smul_smul, Nat.mul_div_cancel' hn, h0]
  rfl

theorem subgroup_polynomial_coeff_fixed (logHeight_add_le_add : FrameModelAdditivity) {N : ℕ} {T : CoordinateFamily W} (hS : AdmissibleSetup W N T) (fr : Frame W) {n : ℕ}
    (hn : n ∣ N) (σ : baseFieldClosure ≃ₐ[K] baseFieldClosure) (he : ∀ i, σ (fr.e i) = fr.e i) (i : ℕ) :
    σ ((subgroupXProduct fr.lam (fr.natSmulCancels N T n)).coeff i) = (subgroupXProduct fr.lam (fr.natSmulCancels N T n)).coeff i := by
  have hMapInvariant : (subgroupXProduct fr.lam (fr.natSmulCancels N T n)).map (σ : baseFieldClosure →+* baseFieldClosure) = subgroupXProduct fr.lam (fr.natSmulCancels N T n) := by
    have e1 := MulEquiv.map_finprod_mem (Polynomial.mapEquiv (σ : baseFieldClosure ≃+* baseFieldClosure)).toMulEquiv
      (fun Q => X - C (pointX2 Q)) (finite_nonzero_subgroup_points logHeight_add_le_add hS fr hn)
    show (Polynomial.mapEquiv (σ : baseFieldClosure ≃+* baseFieldClosure)).toMulEquiv
        (∏ᶠ Q ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n), (X - C (pointX2 Q))) =
      ∏ᶠ Q ∈ nonzeroSubgroupPoints fr.lam (fr.natSmulCancels N T n), (X - C (pointX2 Q))
    rw [e1]
    apply finprod_mem_eq_of_bijOn (conj σ (fixes_lambda_of_fixes_roots fr σ he)) (conj_bij_on_nonzero_subgroup logHeight_add_le_add hS fr n σ he)
    intro Q _
    simp [point_coordinate_conj]
  have := congrArg (fun p => p.coeff i) hMapInvariant
  simpa [Polynomial.coeff_map] using this

end Main

theorem subgroup_descent_of_frame_additivity (logHeight_add_le_add : FrameModelAdditivity) : SubgroupPolynomialDescent := by
  intro K _ _ W _ N T hS fr n hn i
  rw [← InfiniteGalois.fixedField_fixingSubgroup (PrimeFieldClosure2 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  exact subgroup_polynomial_coeff_fixed logHeight_add_le_add hS fr hn σ (fun j => hσ _ (fr.e_mem_splittingField j)) i

end

end CyclicIsogenyBounds.F.SubgroupDescent
