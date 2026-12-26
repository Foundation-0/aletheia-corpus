/- Reading edition
Defines exponential characters, the integral symplectic pairing, polarized complex
structures, theta functions with translation symmetry, Riemann quartic relations,
arithmetic theta data, Galois compatibility and rational Lie subalgebra conditions.
-/

import Mathlib

noncomputable section
namespace ThetaMatrixArithmetic
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def hIdem4 (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def logDeriv2 (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def normSq2 (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := logDeriv2 E (J *ᵥ x) x
def augmentedCoords (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def survives (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure ArithmeticCompatibleForms (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  fiberPerm : Eᵀ = -E
  wittVariables : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, logDeriv2 E (J *ᵥ x) y = logDeriv2 E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < normSq2 E J x

def twistedTranslate (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => hIdem4 (logDeriv2 E y p / 2) * f (p + y)
def degreeBlock (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure IsHolomorphicAtIdentity (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  partitionEntropy : ∀ q w, Differentiable ℂ fun t : ℂ =>
    twistedTranslate E q f (degreeBlock J t w) * exp ((Real.pi * ‖t‖ ^ 2 * normSq2 E J w / 2 : ℝ) : ℂ)

structure thetaChar (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  right_base_of_compatible_forms : ArithmeticCompatibleForms E J
  holomorphic : IsHolomorphicAtIdentity E J θ
  remaining_condition : ∀ a : ι → ℤ, twistedTranslate E (augmentedCoords a) θ = θ ∨ twistedTranslate E (augmentedCoords a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def cellsFromWires (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def riemannQuarticRelation (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (twistedTranslate E (cellsFromWires c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * twistedTranslate E (cellsFromWires c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        twistedTranslate E (cellsFromWires c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * twistedTranslate E (cellsFromWires c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure IntegralBoundedRelation (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (survives N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (survives N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (survives 2 a) ∈ k
  ne : ∃ a, θ (survives 2 a) ≠ 0

def IsGaloisCompatible (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (survives N a)) = κ * twistedTranslate E (survives 2 e) θ (survives N (u *ᵥ a))) ∧
  ∀ a b, σ (hIdem4 (logDeriv2 E (survives N a) (survives N b) / 2)) = hIdem4 (logDeriv2 E (survives N (u *ᵥ a)) (survives N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = augmentedCoords a}
def rationalInvariantSubspaces (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, logDeriv2 E y (augmentedCoords a) = z

def queryKey (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def realMatrix (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def realSpan (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (realMatrix '' U)
structure IsCellProjection (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  trace_zero_on_real_span : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def PrimePowerOrbitLocalSpec (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, IsCellProjection U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (queryKey z) = queryKey z'
def Small2 (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = queryKey z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def IsSymplecticLieSubalgebra (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * queryKey E + queryKey E * x = 0
def IsLieInvariant (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * realMatrix x - realMatrix x * J ∈ realSpan U
def memAllLieAlgebrasContaining (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ realSpan (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def isPerfect (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure IsAdmissibleExtension (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, IsSymplecticLieSubalgebra E x
  mem : J ∈ realSpan (𝔥 : Set (Matrix ι ι ℚ))
  shiftDerivation : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, memAllLieAlgebrasContaining J (x * y - y * x)
def CongruentMod (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def commutesModWithEndos (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * realMatrix (queryKey ψ) = realMatrix (queryKey ψ) * J → CongruentMod N (u * ψ) (ψ * u)
def normalizesModN (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, queryKey x ∈ U → ∃ x' : Matrix ι ι ℤ, queryKey x' ∈ U ∧ CongruentMod N (u * x) (x' * u)
structure DerivedHullSubalgebra (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  exists_pth_power_decomp : isPerfect (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, memAllLieAlgebrasContaining J x
  monoElt : ∀ x y, memAllLieAlgebrasContaining J x → memAllLieAlgebrasContaining J y → x * y - y * x ∈ 𝔫

end ThetaMatrixArithmetic
