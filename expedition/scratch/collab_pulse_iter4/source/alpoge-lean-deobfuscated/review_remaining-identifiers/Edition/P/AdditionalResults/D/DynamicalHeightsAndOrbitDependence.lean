/- Reading edition
Defines height-function and backward-orbit structures, the Schwarzian derivative, minimal
algebraic dependence, injective polynomial orbits, and ultrafilter algebraic and linear
relations among iterated polynomial values over Q̄.
-/

import Mathlib
set_option autoImplicit false
open Polynomial Filter IntermediateField
open scoped ENNReal
noncomputable section
namespace SupportingFramework
abbrev AlgNumbers : Type := AlgebraicClosure ℚ

def IsChebyshevType {k : Type} [Field k] (f : k[X]) : Prop :=
  ∃ p q c : k, (f - C p) * (f - C q) = C c * ((X - C p) * (X - C q)) * derivative f ^ 2

structure HeightFunctionData (Ω : Type) [Field Ω] [Algebra AlgNumbers Ω] where
  S : IntermediateField AlgNumbers Ω
  K : IntermediateField AlgNumbers Ω
  ht : Ω → ℝ≥0∞
  fin : ∀ a ∈ S, ht a ≠ ⊤
  hFieldIncl : ∀ a, a ∈ K ↔ a ∈ S ∧ ht a = 0
  add : ∀ a b, ht (a + b) ≤ ht a + ht b
  mul : ∀ a b, ht (a * b) ≤ ht a + ht b
  inv : ∀ a, ht a⁻¹ = ht a
  rat : ∀ (p q : Polynomial K) (a : Ω), IsCoprime p q → aeval a q ≠ 0 →
    ht (aeval a p / aeval a q) = (max p.natDegree q.natDegree : ℕ) * ht a
  root : ∀ (p : Polynomial Ω) (a : Ω), p.Monic → p.eval a = 0 → ht a ≤ ∑ i ∈ Finset.range p.natDegree, ht (p.coeff i)
  box : ∀ (a b s z : Ω) (m n : ℕ), s ≠ 0 →
    s ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} →
    s * z ∈ Submodule.span K {c | ∃ i ≤ m, ∃ j ≤ n, c = a ^ i * b ^ j} → ht z ≤ m * ht a + n * ht b
  hDeriv40 : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (y : ι → Ω) (g : Ω) (δ : Derivation AlgNumbers Ω Ω) (i : ι),
    AlgebraicIndependent AlgNumbers y → (∀ j, y j ∈ S) → g ∈ S → IsAlgebraic (adjoin AlgNumbers (Set.range y)) g →
    (∀ j, δ (y j) = if j = i then 1 else 0) → ht (δ g) ≤ 2 * (ht g + ∑ j, ht (y j))

structure BackwardOrbit {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (H : HeightFunctionData Ω) where
  f : AlgNumbers[X]
  two : 2 ≤ f.natDegree
  z : ℕ → Ω
  mem : ∀ a, z a ∈ H.S
  step : ∀ a, aeval (z (a + 1)) f = z a
  pos : H.ht (z 0) ≠ 0

def schwarzianDerivative {Ω : Type} [Field Ω] [Algebra AlgNumbers Ω] (f : AlgNumbers[X]) (x : Ω) : Ω :=
  aeval x (derivative^[3] f) / aeval x (derivative f) - 3 / 2 * (aeval x (derivative^[2] f) / aeval x (derivative f)) ^ 2

def MinimallyAlgDependent (K : Type) [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] {ι : Type} (y : ι → Ω) : Prop :=
  ¬ AlgebraicIndependent K y ∧ ∀ i : ι, AlgebraicIndependent K fun j : {j : ι // j ≠ i} => y j.1

def EventuallyAlgDependent {I ι : Type} (U : Ultrafilter I) (ξ : ι → I → AlgNumbers) : Prop :=
  ∃ P : MvPolynomial ι AlgNumbers, P ≠ 0 ∧ ∀ᶠ t in U, MvPolynomial.eval (fun i => ξ i t) P = 0

def orbitValue (f : AlgNumbers[X]) (x : AlgNumbers) (n : ℕ) : AlgNumbers := (fun a => f.eval a)^[n] x
def HasInjectiveOrbit (f : AlgNumbers[X]) (x : AlgNumbers) : Prop := Function.Injective (orbitValue f x)

def EventuallyAffinelyRelated {I : Type} (U : Ultrafilter I) (m n : I → ℕ) : Prop :=
  ∃ (a b : ℕ) (c : ℤ), 0 < a ∧ 0 < b ∧ ∀ᶠ t in U, (a : ℤ) * m t - b * n t = c

def LiesInFinitelyGeneratedSubgroup {I : Type} (w : I → AlgNumbers) : Prop :=
  ∃ (r : ℕ) (β : Fin r → AlgNumbers) (N : I → Fin r → ℤ), (∀ j, β j ≠ 0) ∧ ∀ t, w t = ∏ j, β j ^ N t j

def OrbitDependenceImpliesRelated (f g : AlgNumbers[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (x y : AlgNumbers) (m n : I → ℕ),
  HasInjectiveOrbit f x → HasInjectiveOrbit g y → Tendsto m U atTop → Tendsto n U atTop →
  EventuallyAlgDependent U ![fun t => orbitValue f x (m t), fun t => orbitValue g y (n t)] → EventuallyAffinelyRelated U m n

def DegenerateOrbitsRelatedIndices {ι : Type} (f : ι → AlgNumbers[X]) : Prop := ∀ (I : Type) (U : Ultrafilter I) (s : Finset ι) (x : ι → AlgNumbers)
  (n : ι → I → ℕ), (∀ i ∈ s, HasInjectiveOrbit (f i) (x i) ∧ Tendsto (n i) U atTop) →
  EventuallyAlgDependent U (fun i : {i // i ∈ s} => fun t => orbitValue (f i.1) (x i.1) (n i.1 t)) →
  ∃ s' ⊆ s, (∀ i ∈ s', ∀ j ∈ s', EventuallyAffinelyRelated U (n i) (n j)) ∧ EventuallyAlgDependent U (fun i : {i // i ∈ s'} => fun t => orbitValue (f i.1) (x i.1) (n i.1 t))
end SupportingFramework
