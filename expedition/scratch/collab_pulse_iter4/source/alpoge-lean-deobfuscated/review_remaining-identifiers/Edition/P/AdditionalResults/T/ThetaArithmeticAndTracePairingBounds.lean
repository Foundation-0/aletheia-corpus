/- Reading edition
Defines trace orthogonality and commutator constraints, and formulates arithmetic bounds
for theta functions, rational projections, centralizers, and integral matrix congruences.
-/

import P.AdditionalResults.T.ThetaTranscendenceProofStatements

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def Lower2 (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, queryKey B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • queryKey A - queryKey B) * Y).trace = 0
def TraceNondegenerate (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def traceOrthogonal (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def commutatorPreimage (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def IntLatticeEnd (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * realMatrix x = realMatrix x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def rowSchedule {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def flattenMatrix {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def scale2 (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure Environment (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, memAllLieAlgebrasContaining J x → x ∈ C
  lieCenter : IntLatticeEnd J = commutatorPreimage C {0}
  nd : TraceNondegenerate (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (rationalInvariantSubspaces (rowSchedule J) (augmentedCoords (flattenMatrix (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, flattenMatrix x ∈ W ↔ x ∈ realSpan (C : Set (Matrix ι ι ℚ))

def ThetaScalingInvariance : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (thetaChar E J θ → thetaChar E J (s • θ)) ∧ (∀ g, riemannQuarticRelation g E θ → riemannQuarticRelation g E (s • θ)) ∧
  ∀ k Q, absoluteGaloisGroup E θ k Q → absoluteGaloisGroup E (s • θ) k Q

def ThetaBoundsFromHalfPeriods : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), thetaChar E J θ → riemannQuarticRelation g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (cellsFromWires c) ∈ k ∧ IsIntegral ℤ (θ (cellsFromWires c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (cellsFromWires c))‖ ≤ Real.exp η) →
  IntegralBoundedRelation k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def ThetaTensorPowerProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, logDeriv2 (rowSchedule E) (flattenMatrix x) (flattenMatrix y) = (xᵀ * realMatrix (queryKey E) * y).trace ∧ rowSchedule x *ᵥ flattenMatrix y = flattenMatrix (x * y)) ∧
  (ArithmeticCompatibleForms E J → ArithmeticCompatibleForms (rowSchedule E) (rowSchedule J)) ∧ (Std E → Std (rowSchedule E)) ∧ (thetaChar E J θ → thetaChar (rowSchedule E) (rowSchedule J) (scale2 θ)) ∧
  (∀ k η, IntegralBoundedRelation k θ η → IntegralBoundedRelation k (scale2 θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, IsGaloisCompatible E θ N σ u → IsGaloisCompatible (rowSchedule E) (scale2 θ) N σ (rowSchedule u)

def hSizeBound8 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  traceOrthogonal (traceOrthogonal (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, realMatrix x ∈ realSpan (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ realSpan (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ traceOrthogonal (U : Set (Matrix ι ι ℚ)), (realMatrix B * Y).trace = 0

def TraceOrthogonalAndProjectionBounds : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → Small2 (U : Set (Matrix ι ι ℚ)) X → Small2 (traceOrthogonal (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (TraceNondegenerate (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, Lower2 (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def MatrixSubspaceSizeProperties : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → Small2 U X → Small2 U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → Small2 {x | IsSymplecticLieSubalgebra E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), Small2 (U : Set (Matrix ι ι ℚ)) X → Small2 (U' : Set (Matrix ι ι ℚ)) X →
    Small2 ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    Small2 ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ Small2 (commutatorPreimage (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def baseKernel : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ CongruentMod N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, queryKey B ∈ U ∧ CongruentMod N A B) → queryKey A ∈ U

def LieTraceDivisibilityBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), isPerfect (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, queryKey x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, queryKey x ∈ 𝔫 → (∀ y, queryKey y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def hKPow : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), ArithmeticCompatibleForms E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, realMatrix P *ᵥ x ∈ W) ∧ (∀ x ∈ W, realMatrix P *ᵥ x = x) ∧
    (∀ x y, logDeriv2 E (realMatrix P *ᵥ x) y = logDeriv2 E x (realMatrix P *ᵥ y)) ∧ P ∈ IntLatticeEnd J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def EuclideanPlane : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), ArithmeticCompatibleForms E J → ∃ C, Environment J C

def GeometricPointStabilizers : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), thetaChar E J θ → IntegralBoundedRelation k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Environment J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → absoluteGaloisGroup E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * queryKey E * queryKey a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * queryKey E * queryKey a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * queryKey E * w').trace = z

def hEAux7 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), ArithmeticCompatibleForms E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → Environment J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * queryKey E * y).trace = (xᵀ * queryKey E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (queryKey z) = queryKey z') ∧
    ∀ (N : ℤ) u, commutesModWithEndos J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (queryKey u) = queryKey (u + N • m)

def EffectiveLieBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), thetaChar E J θ → IntegralBoundedRelation k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  isPerfect (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, memAllLieAlgebrasContaining J x) → Lower2 (𝔫 : Set (Matrix ι ι ℚ)) q →
  absoluteGaloisGroup E θ k (fun N u => commutesModWithEndos J N u ∧ normalizesModN (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  Small2 (IntLatticeEnd J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, Lower2 (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def hFirstFamily : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def pairedRowProduct : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def BinaryField : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def IntegralScalingHeightBound : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end ThetaMatrixArithmetic
