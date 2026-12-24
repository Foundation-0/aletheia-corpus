/- Reading edition
Combines Lipschitz estimates for Busemann increments with filtration sum bounds to control
the additional error from perturbing the inputs of a ray addition estimate.
-/

module

public import P.Zeta.S.StableRayAdditionEstimate

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv.RayAdditionTransfer

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZetaTheory.ScalarExtensionEquiv
open scoped NNReal

variable {𝔏 : Type*} [CompleteValuedLattice 𝔏] {X : Type*} [MetricSpace X]

theorem isCentered_boxAdd {p q : Filtration2 𝔏} (hp : HasZeroFirstMoment p) (hq : HasZeroFirstMoment q) : HasZeroFirstMoment (p ⊞₂ q) := by
  have h1 := MetricCone.inner_box_left_of_compatible (Filtration2.const (1 : ℝ) : Filtration2 𝔏) p q
  have h2 := MetricCone.inner_box_left_of_compatible (Filtration2.const (-1 : ℝ) : Filtration2 𝔏) p q
  simp only [Filtration2.inner_const_left] at h1 h2
  unfold HasZeroFirstMoment at hp hq ⊢
  exact le_antisymm (by linarith) (by linarith)

theorem norm_from_zero_box_le_add (x y : Filtration2 𝔏) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h1 : dist (x ⊞₂ y) x = norm2 y := by
    rw [dist_comm]
    exact MetricCone.dist_self_box x y
  have h2 := dist_triangle (x ⊞₂ y) x 0
  change dist (x ⊞₂ y) 0 ≤ dist x 0 + norm2 y
  linarith

theorem abs_sub_pairing_ray_le_dist_mul_norm (S : BusemannSystem 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.baseSubmodule) {y y' x : Filtration2 𝔏} (hy : HasZeroFirstMoment y)
    (hy' : HasZeroFirstMoment y') (hx : HasZeroFirstMoment x) :
    |S.busemannDifference Λ y (S.R Λ x) - S.busemannDifference Λ y' (S.R Λ x)| ≤ dist y y' * norm2 x := by
  have hm := S.hRMemZ Λ hΛ x hx
  have h := S.mixed_difference_bound _ hm _ (S.hIndexSubset hΛ) y y' hy hy'
  rw [S.hDistREqNorm Λ hΛ x hx] at h
  have e : S.busemannDifference Λ y (S.R Λ x) - S.busemannDifference Λ y' (S.R Λ x) =
      (S.b y (S.R Λ x) - S.b y' (S.R Λ x)) - (S.b y Λ - S.b y' Λ) := by
    unfold BusemannSystem.busemannDifference
    ring
  rw [e]
  exact h

theorem increment_ray_lipschitz_right (S : BusemannSystem 𝔏 X) {Λ : X} (hΛ : Λ ∈ S.baseSubmodule) {y x x' : Filtration2 𝔏} (hy : HasZeroFirstMoment y)
    (hx : HasZeroFirstMoment x) (hx' : HasZeroFirstMoment x') :
    |S.busemannDifference Λ y (S.R Λ x) - S.busemannDifference Λ y (S.R Λ x')| ≤ norm2 y * dist x x' := by
  have hm := S.hRMemZ Λ hΛ x hx
  have hm' := S.hRMemZ Λ hΛ x' hx'
  have h := S.mixed_difference_bound _ hm _ hm' y 0 hy Filtration2.first_moment_eq_zero2
  rw [S.b_zero _ hm, S.b_zero _ hm', sub_zero, sub_zero] at h
  have hd := S.hNonexpansiveRight Λ hΛ x x' hx hx'
  have e : S.busemannDifference Λ y (S.R Λ x) - S.busemannDifference Λ y (S.R Λ x') = S.b y (S.R Λ x) - S.b y (S.R Λ x') := by
    unfold BusemannSystem.busemannDifference
    ring
  rw [e]
  calc _ ≤ dist y 0 * dist (S.R Λ x) (S.R Λ x') := h
    _ ≤ dist y 0 * dist x x' := mul_le_mul_of_nonneg_left hd dist_nonneg

theorem drop_of_close_inputs (S : BusemannSystem 𝔏 X) {IsAdmissibleExtension : Set (Filtration2 𝔏)} {Y : Finset (Filtration2 𝔏)}
    {P : Finset (Filtration2 𝔏 × Filtration2 𝔏)} {e ε κ r r' : ℝ} {Λ : X} (hΛ : Λ ∈ S.baseSubmodule)
    (hst : S.BoundedTensorSublattice IsAdmissibleExtension Y P e ε Λ) (hL : IsBoundedTestFamily Y P r) (hRadiusCondition : AdmissibleSteps Y r' κ IsAdmissibleExtension) {A : ℝ≥0}
    {ρ θ : ℝ} {u₀ u₁ z₁ w₁ z₂ w₂ : Filtration2 𝔏} (hAAux2 : A • u₀ ∈ Y) (hUZeroWeightBound : HasZeroFirstMoment u₀) (hu₁ : HasZeroFirstMoment u₁)
    (hz₁ : HasZeroFirstMoment z₁) (hw₁ : HasZeroFirstMoment w₁) (hz₂ : z₂ ∈ IsAdmissibleExtension) (hw₂ : HasZeroFirstMoment w₂) (hWBound5 : A • w₂ ∈ IsAdmissibleExtension)
    (hdu : dist u₁ u₀ ≤ θ) (hDistZLe : dist z₁ z₂ ≤ θ) (hDistWLe : dist w₁ w₂ ≤ θ) (hNormUZeroLe : norm2 u₀ ≤ ρ)
    (hnz : norm2 z₁ ≤ ρ) (hNormWOneLe : norm2 w₁ ≤ ρ) (he : e + 2 * κ ≤ 1) (hκ : 0 ≤ κ) :
    |S.busemannDifference Λ z₁ (S.R Λ (A • (u₁ ⊞₂ w₁))) - S.busemannDifference Λ z₁ (S.R Λ (A • w₁))| ≤
      2 * (r' + 1) * √(e + 2 * κ) + κ + r' * √(2 * (e + κ)) + A * θ * (6 * ρ + 4 * θ) := by
  have hθ : 0 ≤ θ := dist_nonneg.trans hdu
  have hρ : 0 ≤ ρ := (MetricCone.normOf_nonneg _).trans hNormUZeroLe
  have hA : (0 : ℝ) ≤ A := A.2
  have hzTwoGood : HasZeroFirstMoment z₂ := (hRadiusCondition z₂ hz₂).1
  have ha₁ : HasZeroFirstMoment (A • (u₁ ⊞₂ w₁)) := BusemannSystem.isCentered_smul (isCentered_boxAdd hu₁ hw₁) A
  have hb₁ : HasZeroFirstMoment (A • (u₀ ⊞₂ w₂)) := BusemannSystem.isCentered_smul (isCentered_boxAdd hUZeroWeightBound hw₂) A
  have hc₁ : HasZeroFirstMoment (A • w₁) := BusemannSystem.isCentered_smul hw₁ A
  have hc₂ : HasZeroFirstMoment (A • w₂) := BusemannSystem.isCentered_smul hw₂ A
  have hNormU1 : norm2 u₁ ≤ ρ + θ := by
    have := dist_triangle u₁ u₀ 0
    change dist u₀ 0 ≤ ρ at hNormUZeroLe
    change dist u₁ 0 ≤ ρ + θ
    linarith
  have hNormZTwoLe : norm2 z₂ ≤ ρ + θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at hDistZLe
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + θ
    linarith
  have hNormSmul2 : norm2 (A • (u₁ ⊞₂ w₁)) ≤ A * (2 * ρ + θ) := by
    rw [MetricCone.normOf_smul]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_from_zero_box_le_add u₁ w₁]) hA
  have hDistScaledSumLe : dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ A * (2 * θ) := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left ((MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (by linarith)) hA
  have hnc : norm2 (A • w₁) ≤ A * ρ := by
    rw [MetricCone.normOf_smul]
    exact mul_le_mul_of_nonneg_left hNormWOneLe hA
  have hdc : dist (A • w₁) (A • w₂) ≤ A * θ := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hDistWLe hA
  have hDistZMulNormSumLe : dist z₁ z₂ * norm2 (A • (u₁ ⊞₂ w₁)) ≤ θ * (A * (2 * ρ + θ)) :=
    mul_le_mul hDistZLe hNormSmul2 (MetricCone.normOf_nonneg _) hθ
  have hNormZMulDistSumLe : norm2 z₂ * dist (A • (u₁ ⊞₂ w₁)) (A • (u₀ ⊞₂ w₂)) ≤ (ρ + θ) * (A * (2 * θ)) :=
    mul_le_mul hNormZTwoLe hDistScaledSumLe dist_nonneg (by linarith)
  have hDistZMulNormWLe : dist z₁ z₂ * norm2 (A • w₁) ≤ θ * (A * ρ) := mul_le_mul hDistZLe hnc (MetricCone.normOf_nonneg _) hθ
  have hNormZMulDistWLe : norm2 z₂ * dist (A • w₁) (A • w₂) ≤ (ρ + θ) * (A * θ) :=
    mul_le_mul hNormZTwoLe hdc dist_nonneg (by linarith)
  have hsum : θ * (A * (2 * ρ + θ)) + (ρ + θ) * (A * (2 * θ)) + θ * (A * ρ) + (ρ + θ) * (A * θ) =
      A * θ * (6 * ρ + 4 * θ) := by ring
  have hZChangeSum := abs_sub_pairing_ray_le_dist_mul_norm S hΛ hz₁ hzTwoGood ha₁
  have E2 := increment_ray_lipschitz_right S hΛ hzTwoGood ha₁ hb₁
  have hZChangeW := abs_sub_pairing_ray_le_dist_mul_norm S hΛ hz₁ hzTwoGood hc₁
  have hWChange := increment_ray_lipschitz_right S hΛ hzTwoGood hc₁ hc₂
  have hDrop := BusemannSystem.BoundedTensorSublattice.drop S hΛ hst hL hRadiusCondition hAAux2 hUZeroWeightBound hz₂ hw₂ hWBound5 he hκ
  rw [abs_le] at hZChangeSum E2 hZChangeW hWChange hDrop ⊢
  constructor <;> linarith [hZChangeSum.1, hZChangeSum.2, E2.1, E2.2, hZChangeW.1, hZChangeW.2, hWChange.1, hWChange.2, hDrop.1, hDrop.2]

end ZetaTheory.ScalarExtensionEquiv.RayAdditionTransfer
