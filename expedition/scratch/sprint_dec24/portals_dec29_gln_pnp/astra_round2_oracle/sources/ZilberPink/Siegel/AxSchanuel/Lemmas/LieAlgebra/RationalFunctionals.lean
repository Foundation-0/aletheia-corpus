import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.Part02
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelZilberPink.AxSchanuelOnArc

private lemma map_mul_ratCast {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (M : Mat g ℝ) (N : Mat g ℚ) :
    (M * N.map (Rat.cast : ℚ → ℝ)).map l = M.map l * N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma ratCast_mul_map {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (N : Mat g ℚ) (M : Mat g ℝ) :
    (N.map (Rat.cast : ℚ → ℝ) * M).map l = N * M.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

private lemma smul_ratCast_map {g : ℕ} (l : ℝ →ₗ[ℚ] ℚ) (r : ℝ) (N : Mat g ℚ) :
    (r • N.map (Rat.cast : ℚ → ℝ)).map l = l r • N := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm, ← Rat.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma spR_real_eq_map_ratCast {g : ℕ} (γ : Sp g) :
    spR ℝ γ = (spR ℚ γ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [spR]

private lemma adR_map_ratCast {g : ℕ} (γ : Sp g) (b : Mat g ℚ) :
    AdR ℝ γ (b.map (Rat.cast : ℚ → ℝ)) = (AdR ℚ γ b).map (Rat.cast : ℚ → ℝ) := by
  have h : ∀ X Y : Mat g ℚ, (X * Y).map (Rat.cast : ℚ → ℝ) =
      X.map (Rat.cast : ℚ → ℝ) * Y.map (Rat.cast : ℚ → ℝ) :=
    fun X Y => Matrix.map_mul (f := Rat.castHom ℝ)
  rw [AdR, AdR, spR_real_eq_map_ratCast, spR_real_eq_map_ratCast, h, h]

private lemma adR_sub_map_ratCast {g : ℕ} (γ : Sp g) (b : Mat g ℚ) :
    AdR ℝ γ (b.map (Rat.cast : ℚ → ℝ)) - b.map (Rat.cast : ℚ → ℝ) =
      (AdR ℚ γ b - b).map (Rat.cast : ℚ → ℝ) := by
  rw [adR_map_ratCast]
  ext i j
  simp

private lemma adR_one {g : ℕ} (R : Type) [CommRing R] (γ : Sp g) : AdR R γ 1 = 1 := by
  have h : ∀ X Y : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ,
      (X * Y).map (Int.cast : ℤ → R) = X.map (Int.cast : ℤ → R) * Y.map (Int.cast : ℤ → R) :=
    fun X Y => Matrix.map_mul (f := Int.castRingHom R)
  have hγ : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  rw [AdR, Matrix.mul_one, spR, spR, ← h, hγ]
  ext i j
  simp [Matrix.one_apply]

private lemma J_real (g : ℕ) :
    Matrix.J (Fin g) ℝ = (Matrix.J (Fin g) ℚ).map (Rat.cast : ℚ → ℝ) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [Matrix.J, Matrix.one_apply, apply_ite]

theorem rational_functional_commutator_identity : A1b := by
  intro g Γ a l
  refine ⟨fun ⟨s, c, hs, h⟩ => ⟨s, fun γ => l (c γ), hs, fun b => ?_⟩, fun ha => ?_⟩
  ·
    have hsum : (∑ γ ∈ s, c γ) • (1 : Mat g ℝ) = 0 := by
      have h1 := h 1
      simp only [Matrix.mul_one, Matrix.one_mul, sub_self, adR_one] at h1
      rw [Finset.sum_smul, ← h1]
    have key : ∀ B : Mat g ℝ, a * B - B * a = ∑ γ ∈ s, c γ • (AdR ℝ γ B - B) := by
      intro B
      have hB : ∑ γ ∈ s, c γ • B = 0 := by
        rw [← Finset.sum_smul, ← Matrix.mul_one B, ← Matrix.mul_smul, hsum, Matrix.mul_zero]
      simp only [smul_sub, Finset.sum_sub_distrib, hB, sub_zero]
      exact h B
    have hb := congrArg (fun M : Mat g ℝ => M.map l) (key (b.map (Rat.cast : ℚ → ℝ)))
    simp only [adR_sub_map_ratCast] at hb
    have hmap : ∀ M N : Mat g ℝ, (M - N).map l = M.map l - N.map l := fun M N => by
      ext i j; simp
    have hmapsum : ∀ F : Sp g → Mat g ℝ, (∑ γ ∈ s, F γ).map l = ∑ γ ∈ s, (F γ).map l :=
      fun F => by ext i j; simp [Matrix.sum_apply]
    rw [hmap, map_mul_ratCast, ratCast_mul_map, hmapsum] at hb
    simp only [smul_ratCast_map] at hb
    have hid : ∀ M : Mat g ℚ, M.map (Rat.cast : ℚ → ℚ) = M := fun M => by ext i j; simp
    simpa [hid] using hb
  ·
    unfold InSymplecticLieAlgebra at ha ⊢
    have h0 := congrArg (fun M : Mat g ℝ => M.map l) ha
    rw [J_real] at h0
    have hmap : ∀ M N : Mat g ℝ, (M + N).map l = M.map l + N.map l := fun M N => by
      ext i j; simp
    rw [hmap, map_mul_ratCast, ratCast_mul_map, Matrix.transpose_map] at h0
    rw [h0]
    exact Matrix.map_zero _ (map_zero l)

end SiegelZilberPink.AxSchanuelOnArc
