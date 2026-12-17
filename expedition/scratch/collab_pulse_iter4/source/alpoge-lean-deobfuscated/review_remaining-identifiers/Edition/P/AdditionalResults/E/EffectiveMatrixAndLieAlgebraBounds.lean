/- Reading edition
Defines dimension-dependent polynomial bounds for trace orthogonals, matrix subspace
operations, compatible projections, trace denominators, and centralizers under arithmetic
hypotheses.
-/

import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.AdditionalResults.T.ThetaArithmeticAndTracePairingBounds
set_option autoImplicit false
noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def EffectiveTraceOrthogonalBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → Small2 (U : Set (Matrix ι ι ℚ)) X → Small2 (traceOrthogonal (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (TraceNondegenerate (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, Lower2 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)
def EffectiveMatrixSubspaceBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 2 R₀ ∧
  ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → Small2 U X → Small2 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → Small2 {x | IsSymplecticLieSubalgebra E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), Small2 (U : Set (Matrix ι ι ℚ)) X → Small2 (U' : Set (Matrix ι ι ℚ)) X →
    Small2 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    Small2 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ Small2 (commutatorPreimage (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)
def EffectiveInvariantProjectionBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 1 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), ArithmeticCompatibleForms E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, realMatrix P *ᵥ x ∈ W) ∧ (∀ x ∈ W, realMatrix P *ᵥ x = x) ∧
    (∀ x y, logDeriv2 E (realMatrix P *ᵥ x) y = logDeriv2 E x (realMatrix P *ᵥ y)) ∧ P ∈ IntLatticeEnd J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c
def EffectiveTraceDualDenominatorBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 4 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), thetaChar E J θ → IntegralBoundedRelation k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Environment J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * queryKey E * queryKey a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * queryKey E * queryKey a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * queryKey E * w').trace = z
def EffectiveSubalgebraProjectionBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 3 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), ArithmeticCompatibleForms E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → Environment J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * queryKey E * y).trace = (xᵀ * queryKey E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (queryKey z) = queryKey z') ∧
    ∀ (N : ℤ) u, commutesModWithEndos J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (queryKey u) = queryKey (u + N • m)
def EffectiveLieCentralizerBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, GrowthBounds.ScaleAtLeast65536 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ GrowthBounds.E 5 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), thetaChar E J θ → IntegralBoundedRelation k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  isPerfect (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, memAllLieAlgebrasContaining J x) → Lower2 (𝔫 : Set (Matrix ι ι ℚ)) q →
  absoluteGaloisGroup E θ k (fun N u => commutesModWithEndos J N u ∧ normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  Small2 (IntLatticeEnd J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, Lower2 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

end ThetaMatrixArithmetic
