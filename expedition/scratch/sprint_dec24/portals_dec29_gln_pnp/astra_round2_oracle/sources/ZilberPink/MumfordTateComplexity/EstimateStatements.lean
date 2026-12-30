import ZilberPink.MumfordTateComplexity.PeriodStatements

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def TraceProjectorDenominator (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∀ A : Matrix ι ι ℤ, ∃ B : Matrix ι ι ℤ, zq B ∈ U ∧ ∀ Y ∈ U, (((N : ℚ) • zq A - zq B) * Y).trace = 0
def Nondeg (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, (∀ y ∈ U, (x * y).trace = 0) → x = 0
def perp (U : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, (x * y).trace = 0}
def bracketTransporter (U U' : Set (Matrix ι ι ℚ)) : Set (Matrix ι ι ℚ) := {x | ∀ y ∈ U, x * y - y * x ∈ U'}
def RationalEndomorphisms (J : Matrix ι ι ℝ) : Set (Matrix ι ι ℚ) := {x | J * qr x = qr x * J}
def Std (E : Matrix ι ι ℤ) : Prop := E * E = -1 ∧ ∀ i j, |E i j| ≤ 1
def bd {R : Type} [Zero R] (A : Matrix ι ι R) : Matrix (ι × ι) (ι × ι) R := blockDiagonal fun _ => A
def vc {R : Type} (x : Matrix ι ι R) : ι × ι → R := fun p => x p.1 p.2
def pw (θ : (ι → ℝ) → ℂ) (x : ι × ι → ℝ) : ℂ := ∏ j, θ fun i => x (i, j)
structure Env (J : Matrix ι ι ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  mt : ∀ x, InMumfordTateLieAlgebra J x → x ∈ C
  cen : RationalEndomorphisms J = bracketTransporter C {0}
  nd : Nondeg (C : Set (Matrix ι ι ℚ))
  least : ∃ W, IsLeast (Through (bd J) (zv (vc (2 • (1 : Matrix ι ι ℤ))))) W ∧
    ∀ x, vc x ∈ W ↔ x ∈ matrixRealSpan (C : Set (Matrix ι ι ℚ))

def D0 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (s : ℂ), s ≠ 0 → (IsNormalThetaFunction E J θ → IsNormalThetaFunction E J (s • θ)) ∧ (∀ g, Quartic g E θ → Quartic g E (s • θ)) ∧
  ∀ k Q, Gal E θ k Q → Gal E (s • θ) k Q

def D3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ)
  (g : ℕ) (k : IntermediateField ℚ ℂ) (η : ℝ), IsNormalThetaFunction E J θ → Quartic g E θ → I ∈ k → 0 ≤ η →
  (∀ c, θ (half c) ∈ k ∧ IsIntegral ℤ (θ (half c)) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (θ (half c))‖ ≤ Real.exp η) →
  Dom k ((2 : ℂ) ^ g • θ) (η + g + Fintype.card ι)

def D5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ),
  (∀ x y : Matrix ι ι ℝ, om (bd E) (vc x) (vc y) = (xᵀ * qr (zq E) * y).trace ∧ bd x *ᵥ vc y = vc (x * y)) ∧
  (Pol E J → Pol (bd E) (bd J)) ∧ (Std E → Std (bd E)) ∧ (IsNormalThetaFunction E J θ → IsNormalThetaFunction (bd E) (bd J) (pw θ)) ∧
  (∀ k η, Dom k θ η → Dom k (pw θ) (Fintype.card ι * η)) ∧
  ∀ N (σ : ℂ ≃+* ℂ) u, Compat E θ N σ u → Compat (bd E) (pw θ) N σ (bd u)

def R1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Submodule ℚ (Matrix ι ι ℚ)),
  perp (perp (U : Set (Matrix ι ι ℚ))) = U ∧ (∀ x, qr x ∈ matrixRealSpan (U : Set (Matrix ι ι ℚ)) ↔ x ∈ U) ∧
  ∀ Y, Y ∈ matrixRealSpan (U : Set (Matrix ι ι ℚ)) ↔ ∀ B ∈ perp (U : Set (Matrix ι ι ℚ)), (qr B * Y).trace = 0

def Z1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (X : ℝ),
  0 ≤ X → Small (U : Set (Matrix ι ι ℚ)) X → Small (perp (U : Set (Matrix ι ι ℚ))) ((X + 2) ^ c) ∧
    (Nondeg (U : Set (Matrix ι ι ℚ)) → ∃ N : ℕ, TraceProjectorDenominator (U : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (X + 2) ^ c)

def Z2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ X : ℝ, 0 ≤ X →
  (∀ (U : Set (Matrix ι ι ℚ)) Y, X ≤ Y → Small U X → Small U Y) ∧
  (∀ E : Matrix ι ι ℤ, Std E → Small {x | IsSkewFor E x} ((X + 2) ^ c)) ∧
  ∀ U U' : Submodule ℚ (Matrix ι ι ℚ), Small (U : Set (Matrix ι ι ℚ)) X → Small (U' : Set (Matrix ι ι ℚ)) X →
    Small ((U ⊔ U' : Submodule ℚ _) : Set (Matrix ι ι ℚ)) X ∧
    Small ((U : Set (Matrix ι ι ℚ)) ∩ U') ((X + 2) ^ c) ∧ Small (bracketTransporter (U : Set (Matrix ι ι ℚ)) U') ((X + 2) ^ c)

def K0 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
  (∀ T : Finset (Matrix ι ι ℤ), ∃ e : ℕ, 0 < e ∧ ∀ (N : ℤ) (A : Matrix ι ι ℤ), (∀ B ∈ T, e * N ∣ (B * A).trace) →
    ∃ A₀, (∀ B ∈ T, (B * A₀).trace = 0) ∧ Cong N A A₀) ∧
  ∀ (U : Submodule ℚ (Matrix ι ι ℚ)) (A : Matrix ι ι ℤ),
    (∀ N : ℕ, 0 < N → ∃ B, zq B ∈ U ∧ Cong N A B) → zq A ∈ U

def TraceDivisibilityBound : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ))
  (q δ : ℕ) (𝒰 : Set (Matrix ι ι ℤ)), Perfect (𝔫 : Set (Matrix ι ι ℚ)) → 0 < q → 0 < δ →
  (∀ u ∈ 𝒰, IsCoprime u.det q ∧ NormMod (𝔫 : Set (Matrix ι ι ℚ)) q u) →
  (∀ q' : ℕ, q' ∣ q → ∀ x, zq x ∈ 𝔫 → (∀ u ∈ 𝒰, (q' : ℤ) ∣ (u * x).trace) → ∀ i j, (q' : ℤ) ∣ δ * x i j) →
  ∀ x, zq x ∈ 𝔫 → (∀ y, zq y ∈ 𝔫 → (q : ℤ) ∣ (x * y).trace) →
    ∀ i j, (q : ℤ) ∣ ((c.factorial * δ) ^ c : ℕ) * x i j

def E1 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (W : Submodule ℝ (ι → ℝ)) (X : ℝ), Pol E J → Std E → (∀ i j, |J i j| ≤ X) → IsRat W → (∀ x ∈ W, J *ᵥ x ∈ W) →
  ∃ P : Matrix ι ι ℚ, (∀ x, qr P *ᵥ x ∈ W) ∧ (∀ x ∈ W, qr P *ᵥ x = x) ∧
    (∀ x y, om E (qr P *ᵥ x) y = om E x (qr P *ᵥ y)) ∧ P ∈ RationalEndomorphisms J ∧ ∀ i j, |(P i j : ℝ)| ≤ (X + 2) ^ c

def E2 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ), Pol E J → ∃ C, Env J C

def E3 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ) (C : Subalgebra ℚ (Matrix ι ι ℚ))
  (𝒪 : AddSubgroup (Matrix ι ι ℤ)) (N' : ℕ), IsNormalThetaFunction E J θ → Dom k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Env J C → 0 < N' → (∀ z : Matrix ι ι ℤ, N' • z ∈ 𝒪) → 1 ∈ 𝒪 → Gal E θ k (fun _ u => ∀ a ∈ 𝒪, u * a ∈ 𝒪) →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c ∧ ∀ w ∈ C, ∀ w' ∈ C,
    (∀ a ∈ 𝒪, ∃ z : ℤ, (wᵀ * zq E * zq a).trace = z) → (∀ a ∈ 𝒪, ∃ z : ℤ, (w'ᵀ * zq E * zq a).trace = z) →
    ∃ z : ℤ, δ * (wᵀ * zq E * w').trace = z

def E4 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (X : ℝ)
  (C : Subalgebra ℚ (Matrix ι ι ℚ)), Pol E J → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) → Env J C →
  ∃ (pr : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) (e : ℕ), 0 < e ∧ (∀ x, pr x ∈ C) ∧ (∀ x ∈ C, pr x = x) ∧
    (∀ x y, ((pr x)ᵀ * zq E * y).trace = (xᵀ * zq E * pr y).trace) ∧
    (∀ i j a b, |(pr (single i j 1) a b : ℝ)| ≤ (X + 2) ^ c) ∧ (∀ z, ∃ z', (e : ℚ) • pr (zq z) = zq z') ∧
    ∀ (N : ℤ) u, CommEnd J (e * N) u → ∃ m : Matrix ι ι ℤ, pr (zq u) = zq (u + N • m)

def E5 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∃ c : ℕ, ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η X : ℝ)
  (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) (q : ℕ), IsNormalThetaFunction E J θ → Dom k θ η → Std E → 0 ≤ X → (∀ i j, |J i j| ≤ X) →
  Perfect (𝔫 : Set (Matrix ι ι ℚ)) → (∀ x ∈ 𝔫, InMumfordTateLieAlgebra J x) → TraceProjectorDenominator (𝔫 : Set (Matrix ι ι ℚ)) q →
  Gal E θ k (fun N u => CommEnd J N u ∧ NormMod (𝔫 : Set (Matrix ι ι ℚ)) N u) →
  Small (RationalEndomorphisms J) ((Module.finrank ℚ k + η + X + 2) ^ c) ∧
    ∃ N : ℕ, TraceProjectorDenominator (𝔫 : Set (Matrix ι ι ℚ)) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + X + 2) ^ c

def F0 : Prop := ∀ (A : Type) [AddCommGroup A] (B : A →+ A →+ ℤ) (ρ : A → A), (∀ x y, B x y = B y x) →
  (∀ x, x ≠ 0 → 0 < B x x) → (∀ x y, B (ρ x) (ρ y) = B x y) → (∀ x, ∃ y, ρ x - x = 4 • y) → ∀ x, ρ x = x

def F1 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (κ : Type) [Fintype κ] (x : κ → ℂ)
  (S : Finset (κ → ℂ)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → (fun i => σ (x i)) ∈ S) →
  ∃ k' : IntermediateField ℚ ℂ, FiniteDimensional ℚ k' ∧ k ≤ k' ∧
    Module.finrank ℚ k' ≤ Module.finrank ℚ k * S.card ∧ ∀ i, x i ∈ k'

def F2 : Prop := ∀ (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (x : ℂ) (η : ℝ), x ∈ k → x ≠ 0 → 0 ≤ η →
  IsIntegral ℤ x → (∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ Real.exp η) → Real.exp (-(Module.finrank ℚ k * η)) ≤ ‖x‖

def F3 : Prop := ∀ (L : Type) [Field L] [NumberField L] (κ : Type) [Fintype κ] (y : κ → L), y ≠ 0 →
  ∃ s : L, s ≠ 0 ∧ ∀ i, IsIntegral ℤ (s * y i) ∧ ∀ φ : L →+* ℂ, ‖φ (s * y i)‖ ≤ Real.exp (Height.logHeight y)

end MumfordTateComplexity
