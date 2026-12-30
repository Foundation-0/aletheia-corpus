import Mathlib

noncomputable section
namespace MumfordTateComplexity
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ee (t : ℝ) : ℂ := exp (2 * Real.pi * I * t)
def om (E : Matrix ι ι ℤ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ y
def nsq (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := om E (J *ᵥ x) x
def zv (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ)
def fr (N : ℕ) (a : ι → ℤ) : ι → ℝ := fun i => (a i : ℝ) / N

structure Pol (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Prop where
  skew : Eᵀ = -E
  uni : IsUnit E.det
  sq : J * J = -1
  sym : ∀ x y, om E (J *ᵥ x) y = om E (J *ᵥ y) x
  pos : ∀ x, x ≠ 0 → 0 < nsq E J x

def Tr (E : Matrix ι ι ℤ) (y : ι → ℝ) (f : (ι → ℝ) → ℂ) : (ι → ℝ) → ℂ :=
  fun p => ee (om E y p / 2) * f (p + y)
def cs (J : Matrix ι ι ℝ) (t : ℂ) (w : ι → ℝ) : ι → ℝ := t.re • w + t.im • J *ᵥ w

structure Hol (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (f : (ι → ℝ) → ℂ) : Prop where
  cont : Continuous f
  ent : ∀ q w, Differentiable ℂ fun t : ℂ =>
    Tr E q f (cs J t w) * exp ((Real.pi * ‖t‖ ^ 2 * nsq E J w / 2 : ℝ) : ℂ)

structure IsNormalThetaFunction (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (θ : (ι → ℝ) → ℂ) : Prop where
  pol : Pol E J
  hol : Hol E J θ
  per : ∀ a : ι → ℤ, Tr E (zv a) θ = θ ∨ Tr E (zv a) θ = -θ
  even : ∀ x, θ (-x) = θ x
  ne : θ ≠ 0

def half (c : ι → Fin 2) : ι → ℝ := fun i => ((c i : ℕ) : ℝ) / 2

def Quartic (g : ℕ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) : Prop :=
  ∃ s : (ι → Fin 2) → ℂ, (∀ c, s c = 1 ∨ s c = -1) ∧ ∀ x y z w : ι → ℝ,
    (2 : ℂ) ^ g * (θ x * θ y * θ z * θ w) = ∑ c, s c *
      (Tr E (half c) θ ((1 / 2 : ℝ) • (x + y + z + w)) * Tr E (half c) θ ((1 / 2 : ℝ) • (x + y - z - w)) *
        Tr E (half c) θ ((1 / 2 : ℝ) • (x - y + z - w)) * Tr E (half c) θ ((1 / 2 : ℝ) • (x - y - z + w)))

structure Dom (k : IntermediateField ℚ ℂ) (θ : (ι → ℝ) → ℂ) (η : ℝ) : Prop where
  nonneg : 0 ≤ η
  int : ∀ N a, 0 < N → IsIntegral ℤ (θ (fr N a))
  conj : ∀ (σ : ℂ ≃+* ℂ) N a, 0 < N → ‖σ (θ (fr N a))‖ ≤ Real.exp η
  sup : ∀ x, ‖θ x‖ ≤ Real.exp η
  mem : ∀ a, θ (fr 2 a) ∈ k
  ne : ∃ a, θ (fr 2 a) ≠ 0

def Compat (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (N : ℕ) (σ : ℂ → ℂ) (u : Matrix ι ι ℤ) : Prop :=
  (∃ (κ : ℂ) (e : ι → ℤ), ∀ a, σ (θ (fr N a)) = κ * Tr E (fr 2 e) θ (fr N (u *ᵥ a))) ∧
  ∀ a b, σ (ee (om E (fr N a) (fr N b) / 2)) = ee (om E (fr N (u *ᵥ a)) (fr N (u *ᵥ b)) / 2)

def IsRat (W : Submodule ℝ (ι → ℝ)) : Prop := W ≤ Submodule.span ℝ {x | x ∈ W ∧ ∃ a, x = zv a}
def Through (J : Matrix ι ι ℝ) (ω : ι → ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {W | IsRat W ∧ (∀ x ∈ W, J *ᵥ x ∈ W) ∧ ω ∈ W}
def Dual (E : Matrix ι ι ℤ) (L : AddSubgroup (ι → ℤ)) (y : ι → ℝ) : Prop :=
  ∀ a ∈ L, ∃ z : ℤ, om E y (zv a) = z

def zq (z : Matrix ι ι ℤ) : Matrix ι ι ℚ := z.map (Int.cast : ℤ → ℚ)
def qr (x : Matrix ι ι ℚ) : Matrix ι ι ℝ := x.map (Rat.cast : ℚ → ℝ)
def matrixRealSpan (U : Set (Matrix ι ι ℚ)) : Submodule ℝ (Matrix ι ι ℝ) := Submodule.span ℝ (qr '' U)
structure IsProj (U : Set (Matrix ι ι ℚ)) (p : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  mem : ∀ x, p x ∈ U
  fix : ∀ x ∈ U, p x = x
  orth : ∀ x, ∀ y ∈ U, trace ((x - p x) * y) = 0
def Den (U : Set (Matrix ι ι ℚ)) (N : ℕ) : Prop :=
  0 < N ∧ ∃ p, IsProj U p ∧ ∀ z : Matrix ι ι ℤ, ∃ z', (N : ℚ) • p (zq z) = zq z'
def Small (U : Set (Matrix ι ι ℚ)) (X : ℝ) : Prop :=
  U ⊆ Submodule.span ℚ {x | x ∈ U ∧ ∃ z : Matrix ι ι ℤ, x = zq z ∧ ∀ i j, (|z i j| : ℝ) ≤ X}
def IsSkewFor (E : Matrix ι ι ℤ) (x : Matrix ι ι ℚ) : Prop := xᵀ * zq E + zq E * x = 0
def Norm (J : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℚ)) : Prop := ∀ x ∈ U, J * qr x - qr x * J ∈ matrixRealSpan U
def InMumfordTateLieAlgebra (J : Matrix ι ι ℝ) (x : Matrix ι ι ℚ) : Prop :=
  ∀ 𝔪 : LieSubalgebra ℚ (Matrix ι ι ℚ), J ∈ matrixRealSpan (𝔪 : Set (Matrix ι ι ℚ)) → x ∈ 𝔪
def Perfect (U : Set (Matrix ι ι ℚ)) : Prop :=
  U ⊆ Submodule.span ℚ {z | ∃ x ∈ U, ∃ y ∈ U, z = x * y - y * x}
structure Adm (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (𝔥 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  sp : ∀ x ∈ 𝔥, IsSkewFor E x
  mem : J ∈ matrixRealSpan (𝔥 : Set (Matrix ι ι ℚ))
  der : ∀ x ∈ 𝔥, ∀ y ∈ 𝔥, InMumfordTateLieAlgebra J (x * y - y * x)
def Cong (N : ℤ) (x y : Matrix ι ι ℤ) : Prop := ∀ i j, N ∣ (x - y) i j
def CommEnd (J : Matrix ι ι ℝ) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ ψ : Matrix ι ι ℤ, J * qr (zq ψ) = qr (zq ψ) * J → Cong N (u * ψ) (ψ * u)
def NormMod (U : Set (Matrix ι ι ℚ)) (N : ℤ) (u : Matrix ι ι ℤ) : Prop :=
  ∀ x : Matrix ι ι ℤ, zq x ∈ U → ∃ x' : Matrix ι ι ℤ, zq x' ∈ U ∧ Cong N (u * x) (x' * u)
structure IsDer (J : Matrix ι ι ℝ) (𝔫 : LieSubalgebra ℚ (Matrix ι ι ℚ)) : Prop where
  perf : Perfect (𝔫 : Set (Matrix ι ι ℚ))
  sub : ∀ x ∈ 𝔫, InMumfordTateLieAlgebra J x
  br : ∀ x y, InMumfordTateLieAlgebra J x → InMumfordTateLieAlgebra J y → x * y - y * x ∈ 𝔫

end MumfordTateComplexity
