/- Reading edition
Defines normalized logarithmic radicals and discriminants, Galois-stable cyclic subgroups,
and conditional bounds relating their orders to field degrees and elliptic curve heights.
-/

import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds

open NumberField IsDedekindDomain Height Polynomial WeierstrassCurve.Affine

noncomputable section

abbrev affineHeight2 {F : Type*} [Field F] [CharZero F] (t : F) : ℝ := absLogHeight₁ t

def radicalNorm (F : Type*) [Field F] [NumberField F] (x : F) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F),
    if v.valuation F x ≠ 1 ∨ v.valuation F (1 - x) ≠ 1 then (Ideal.absNorm v.asIdeal : ℝ) else 1

def normalizedLogRadical (F : Type*) [Field F] [NumberField F] (t : F) : ℝ :=
  Real.log (radicalNorm F t) / (Module.finrank ℚ F : ℝ)

def normalizedLogDiscriminant (F : Type*) [Field F] [NumberField F] : ℝ :=
  Real.log |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ)

def UniformHeightInequality (A : ℝ) (B : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (t : F), t ≠ 0 → t ≠ 1 →
    affineHeight2 t ≤ A * (Module.finrank ℚ F : ℝ) ^ B * (1 + normalizedLogRadical F t + normalizedLogDiscriminant F)

noncomputable instance instDecidableEqAlgebraicClosure (K : Type) [Field K] : DecidableEq (AlgebraicClosure K) :=
  Classical.decEq _

abbrev CoordinateFamily {K : Type} [Field K] (W : WeierstrassCurve K) : Type :=
  (W.toAffine⁄(AlgebraicClosure K)).Point

abbrev galoisPointMap {K : Type} [Field K] (W : WeierstrassCurve K)
    (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) : CoordinateFamily W →+ CoordinateFamily W :=
  Point.map (W' := W.toAffine) (σ : AlgebraicClosure K →ₐ[K] AlgebraicClosure K)

def HasStableCyclicSubgroup {K : Type} [Field K] (W : WeierstrassCurve K) (N : ℕ) : Prop :=
  ∃ T : CoordinateFamily W, addOrderOf T = N ∧
    ∀ σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, galoisPointMap W σ T ∈ AddSubgroup.zmultiples T

def HasNonScalarRationalEndomorphism {K : Type} [Field K] (W : WeierstrassCurve K) : Prop :=
  ∃ φ : CoordinateFamily W →+ CoordinateFamily W, (∀ n : ℤ, ∃ P : CoordinateFamily W, φ P ≠ n • P) ∧
    ∃ a b : (AlgebraicClosure K)[X], b ≠ 0 ∧
      ∀ (x y : AlgebraicClosure K) (h : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular x y),
        b.eval x ≠ 0 → ∃ (y' : AlgebraicClosure K)
          (h' : (W.toAffine⁄(AlgebraicClosure K)).Nonsingular (a.eval x / b.eval x) y'),
          φ (Point.some x y h) = Point.some (a.eval x / b.eval x) y' h'

def IsogenyHeightBound (c κ : ℝ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
    ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
      (N : ℝ) ≤ c * ((Module.finrank ℚ K : ℝ) * (1 + affineHeight2 W.j)) ^ κ

def isogenyBoundFactor (A : ℝ) (B : ℕ) (d : ℕ) : ℕ := ⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊

def k1_2 : ℕ := 10 ^ 53

def OrderOrJHeightBound : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → UniformHeightInequality A B →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      HasStableCyclicSubgroup W N →
        N ≤ isogenyBoundFactor A B (Module.finrank ℚ K) ^ k1_2 ∨
          affineHeight2 W.j ≤ (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) ^ k1_2 * Real.log (6 * N)

def ConditionalIsogenyOrderBound : Prop :=
  ∀ (A : ℝ) (B : ℕ) (c κ : ℝ), 1 ≤ A → UniformHeightInequality A B → 1 ≤ c → 1 ≤ κ → IsogenyHeightBound c κ →
    ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ),
      ¬ HasNonScalarRationalEndomorphism W → HasStableCyclicSubgroup W N →
        (N : ℝ) ≤ 6 * c ^ 2 * (2 * κ * (isogenyBoundFactor A B (Module.finrank ℚ K) : ℝ) ^ (k1_2 + 2)) ^ (2 * κ)

theorem has_stable_cyclic_subgroup_one {K : Type} [Field K] (W : WeierstrassCurve K) : HasStableCyclicSubgroup W 1 :=
  ⟨0, addOrderOf_zero, fun σ => by simp⟩

theorem auxiliary_bound_ge_1024 {A : ℝ} (hA : 1 ≤ A) (B : ℕ) {d : ℕ} (hd : 1 ≤ d) : 1024 ≤ isogenyBoundFactor A B d := by
  unfold isogenyBoundFactor
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hOneLeSixD : (1 : ℝ) ≤ 6 * (d : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ (6 * (d : ℝ)) ^ (B + 4) := one_le_pow₀ hOneLeSixD
  have h2 : (1024 : ℝ) ≤ 1024 * A * (6 * (d : ℝ)) ^ (B + 4) := by nlinarith
  have h3 : ((1024 : ℕ) : ℝ) ≤ (⌈1024 * A * (6 * (d : ℝ)) ^ (B + 4)⌉₊ : ℝ) :=
    le_trans (by norm_num) (le_trans h2 (Nat.le_ceil _))
  exact_mod_cast h3

end

end CyclicIsogenyBounds
