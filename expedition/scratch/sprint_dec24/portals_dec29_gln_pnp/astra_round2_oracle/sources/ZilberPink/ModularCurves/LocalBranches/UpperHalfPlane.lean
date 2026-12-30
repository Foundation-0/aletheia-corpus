import Mathlib
import ZilberPink.ModularCurves.LocalBranches.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves.P.LocalBranches

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

theorem norm_expTwoPiI_lt_one {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) : ‖ee u‖ < 1 := by
  rw [norm_expTwoPiI₄, ← Real.exp_zero]
  have h : 0 < u.im := hu
  exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])

theorem expTwoPiI_mem_ball₂ {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) : ee u ∈ ball (0 : ℂ) 1 := by
  simpa [mem_ball, dist_zero_right] using norm_expTwoPiI_lt_one hu

theorem beta_im {n : ℕ} (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) (k : Fin n) :
    P.y0 ≤ (P.β u k).im := by
  have h1 := P.im_ge k (ee u) (expTwoPiI_mem_ball₂ hu)
  have h2 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) (le_of_lt hu)
  simp only [Piece.β, Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero]
  linarith

theorem beta_mem_Hc {n : ℕ} (P : Piece n) {u : ℂ} (hu : u ∈ UpperHalfPlaneSet₅) (k : Fin n) : P.β u k ∈ UpperHalfPlaneSet₅ :=
  lt_of_lt_of_le P.y0_pos (beta_im P hu k)

theorem moebius_coe_eq_smul (γ : SL(2, ℤ)) (τ : ℍ) : moebiusActionComplex γ (τ : ℂ) = ((γ • τ : ℍ) : ℂ) := by
  rw [coe_specialLinearGroup_apply]
  simp [moebiusActionComplex]

theorem jInvariant_moebius (hJ1 : J1) (γ : SL(2, ℤ)) {w : ℂ} (hw : w ∈ UpperHalfPlaneSet₅) : modularJComplex₂ (moebiusActionComplex γ w) = modularJComplex₂ w := by
  let τ : ℍ := ⟨w, hw⟩
  have hτ : (τ : ℂ) = w := rfl
  have h := moebius_coe_eq_smul γ τ
  rw [hτ] at h
  rw [h, jC_coe_eq_jF, (hJ1.2.1 γ τ).1, ← jC_coe_eq_jF, hτ]

theorem jInvariantTuple_act (hJ1 : J1) {n : ℕ} (γ : Fin n → SL(2, ℤ)) {z : Fin n → ℂ} (hz : ∀ k, z k ∈ UpperHalfPlaneSet₅) :
    modularJTuple₂ (act γ z) = modularJTuple₂ z := by
  funext k
  exact jInvariant_moebius hJ1 (γ k) (hz k)

end ZilberPinkModularCurves.P.LocalBranches
