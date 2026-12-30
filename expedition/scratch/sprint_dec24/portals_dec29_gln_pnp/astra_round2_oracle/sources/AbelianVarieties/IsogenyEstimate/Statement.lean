import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev hgt {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def radNorm (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def radAbc (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (radNorm F t) / (Module.finrank ℚ F : ℝ)

def logRootDiscriminant (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def AbcPoly (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    hgt t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + radAbc F t + logRootDiscriminant F)

noncomputable instance decidableEq_algebraicClosure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev Pt {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev gal {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : Pt W →+ Pt W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def StableCyclic {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : Pt W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, gal W σ T ∈ AddSubgroup.zmultiples T

def WeierstrassHasComplexMultiplication {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : Pt W →+ Pt W, (∀ n : ℤ, ∃ P : Pt W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def CyclicIsogenyEstimateWithConstants (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ WeierstrassHasComplexMultiplication W → StableCyclic W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + hgt W.j)) ^ κ

def IsogenyBoundConstant (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def k1 : ℕ := 10 ^ 53

def CyclicSubgroupBoundOfAbc : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → AbcPoly A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      StableCyclic W N →
        N ≤ IsogenyBoundConstant A B (Module.finrank ℚ K) ^ k1 ∨
          hgt W.j ≤ (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) ^ k1 * Real.log (6 * N)

def NonCMBoundOfAbcAndIsogenyEstimate : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → AbcPoly A B → 1 ≤ c → 1 ≤ κ → CyclicIsogenyEstimateWithConstants c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ WeierstrassHasComplexMultiplication W → StableCyclic W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (IsogenyBoundConstant A B (Module.finrank ℚ K) : ℝ) ^ (k1 + 2)) ^ (2 * κ)

theorem stableCyclic_one {K : Type} [Field K] (W : WeierstrassCurve K) : StableCyclic W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem le_isogenyBoundConstant {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ IsogenyBoundConstant A B d := by
  unfold IsogenyBoundConstant
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h6 : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ h6
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end IsogenyEstimate
