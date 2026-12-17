/- Reading edition
Proves a quartic addition relation for level h theta values, expressing a product of four
theta values as a sum over half-period shifts weighted by roots of unity.
-/

import P.AdditionalResults.U.UnlikelyIntersectionStatements
import P.Siegel.T.ThetaQuarticAdditionFormula

set_option autoImplicit false
noncomputable section
namespace Siegel2.IsKeyConsistent
open Matrix Complex Siegel2.uniformHeightOrSubspace Siegel2.GaloisActionOnDomainPoints

theorem level_theta_quartic_relation {g h : ℕ} (h0 : 0 < h) {τ : CoordinateFamily g} (hτ : τ ∈ siegelProof g) (a b c d y : AuxVar2 g)
    (e : a + b + c + d + (2 : ℤ) • y = 0) : 2 ^ g * (hShiftIndep2 h τ a * hShiftIndep2 h τ b * hShiftIndep2 h τ c * hShiftIndep2 h τ d) =
    ∑ m : SymplecticIndex g → Fin 2, intToComplex h (4 * h ^ 2 * 0 + 2 * h * toFamily2 y (basisThreePointLimit m)) * (hShiftIndep2 h τ (a + y + (h : ℤ) • basisThreePointLimit m) *
      hShiftIndep2 h τ (b + y + (h : ℤ) • basisThreePointLimit m) * hShiftIndep2 h τ (c + y + (h : ℤ) • basisThreePointLimit m) * hShiftIndep2 h τ (d + y + (h : ℤ) • basisThreePointLimit m)) := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have u : ∀ a, hShiftIndep2 h τ a = complexEquality τ ((2 * h : ℂ)⁻¹ • matrixCentralizer a) := fun a => (theta_rational_eq τ a _).trans (by push_cast; rfl)
  have v : ∀ a m : AuxVar2 g, (2 * h : ℂ)⁻¹ • matrixCentralizer (a + (h : ℤ) • m) = (2 * h : ℂ)⁻¹ • matrixCentralizer a + (2 : ℂ)⁻¹ • matrixCentralizer m := fun a m => by
    rw [map_add, intVecToComplex_zsmul, smul_add, smul_smul]; congr 2; push_cast; field_simp
  · simp only [u, v]
    simp only [map_add, smul_add]
    rw [exists_complex_compatible_form hτ (y := (2 * h : ℂ)⁻¹ • matrixCentralizer y) (by
      simp only [← smul_add, ← map_add]; rw [add_assoc _ y, ← two_smul ℤ y, e, map_zero, smul_zero])]
    refine Finset.sum_congr rfl fun m _ => congrArg (· * _) ?_
    rw [form_smul_left, form_intCast_eq, intToComplex]; congr 1; push_cast; field_simp; ring

theorem exists_root_pow_eq {h : ℕ} (h0 : 0 < h) (n : ℤ) : ∃ k : ℕ, intToComplex h n = seq2 (2 * h) ^ k := by
  have : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg n (show (8 * h ^ 2 : ℤ) ≠ 0 by positivity))
  refine ⟨k, ?_⟩
  rw [← Int.emod_add_mul_ediv n (8 * h ^ 2), hk, intToComplex, seq2, ex, ex, ← exp_nat_mul, exp_eq_exp_iff_exists_int]
  refine ⟨n / (8 * h ^ 2), ?_⟩
  generalize n / (8 * h ^ 2) = q
  push_cast
  field_simp
  ring

end Siegel2.IsKeyConsistent

namespace GrowthBounds.U.AlgebraicRelationProperty
open Siegel2 Siegel2.uniformHeightOrSubspace Siegel2.IsKeyConsistent

theorem published_result : AlgebraicRelationProperty := by
  rintro g _ _ h0 ⟨f, rfl⟩ ⟨t, rfl⟩
  have t0 := Nat.pos_of_mul_pos_left h0
  have hfPos : 0 < f := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h0)
  refine ⟨fun c => ⟨fun i => ⟨c i * t, Nat.mul_lt_mul_of_pos_right (c i).2 t0⟩, fun τ => congrArg (exceptionRateNNReal τ)
    (funext fun i => by push_cast; field_simp)⟩, ?_⟩
  rw [mul_assoc]
  have h0 := Nat.mul_pos hfPos t0
  generalize f * t = h at h0
  intro x
  have p : (0 : ℤ) < 2 * h := by positivity
  have nu : ∀ τ (c : LayeredIndex g (2 * h)), thetaConstantAtLevel (2 * h) τ c = hShiftIndep2 h τ fun i => (c i : ℕ) := fun τ c =>
    congrArg (exceptionRateNNReal τ) (funext fun i => by push_cast; rfl)
  have dec : ∀ w : AuxVar2 g, ∃ (r : LayeredIndex g (2 * h)) (n : AuxVar2 g), w = (fun i => ((r i : ℕ) : ℤ)) + (2 * h : ℤ) • n := fun w =>
    ⟨fun i => ⟨(w i % (2 * h)).toNat, by have := Int.emod_lt_of_pos (w i) p; omega⟩, fun i => w i / (2 * h),
      funext fun i => by simp [Int.emod_nonneg _ p.ne', Int.emod_add_mul_ediv]⟩
  let a : AuxVar2 g := fun i => (x i : ℕ)
  choose r n e using fun m => dec (a + a + (h : ℤ) • basisThreePointLimit m)
  choose k hk using exists_root_pow_eq h0
  refine ⟨fun m => k (4 * h ^ 2 * 0 + 2 * h * toFamily2 a (basisThreePointLimit m)) + k (4 * h ^ 2 * signMatrix (n m) + 2 * h * toFamily2 (n m) fun i =>
    (r m i : ℕ)), r, fun m i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 hfPos⟩, fun τ hτ => ?_⟩
  have S := (theta_quartic_relation_holds g h h0 τ hτ).1
  have := level_theta_quartic_relation h0 hτ a (-a) (-a) (-a) a (by rw [two_smul]; abel)
  rw [S.even] at this
  refine (congrArg _ (by rw [nu]; ring)).trans (this.trans (Finset.sum_congr rfl fun m _ => ?_))
  rw [e, S.remaining_condition, neg_add_cancel, zero_add, pow_add, ← hk, ← hk, nu, show hShiftIndep2 h τ ((h : ℤ) • basisThreePointLimit m) = thetaConstantAtLevel (2 * f) τ
    fun i => ⟨m i * f, Nat.mul_lt_mul_of_pos_right (m i).2 hfPos⟩ from congrArg (exceptionRateNNReal τ) (funext fun i => by
      simp only [basisThreePointLimit, Pi.smul_apply, smul_eq_mul]; push_cast; field_simp)]
  ring

end GrowthBounds.U.AlgebraicRelationProperty
