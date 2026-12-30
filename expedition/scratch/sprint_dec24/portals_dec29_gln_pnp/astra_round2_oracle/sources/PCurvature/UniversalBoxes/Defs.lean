import PCurvature.DifferentialEquations.Defs
import PCurvature.Hull.Statement

noncomputable section
namespace PCurvatureTheory
open Filter Real Polynomial
open scoped PowerSeries

structure Universal (P : Finset ℂ) where
  W : Type
  [fintype : Fintype W]
  word : W → List (Chart P × Chart P)
  box : Hull.Box W Unit
  A : box.I → box.J → ℤ

attribute [instance] Universal.fintype

namespace Universal
variable {P : Finset ℂ} (U : Universal P)

def jets (W N : ℕ) : Set (U.W → Fin W → ℂ) := {b | (fun k => b k.1 (k.2 ())) ∈ U.box.body (fun i j => U.A i j) W N}

def value {W : ℕ} {𝔸 : Type*} [Semiring 𝔸] [Module ℂ 𝔸] (b : U.W → Fin W → ℂ) (M : Cochain P 𝔸) (n : Fin W) : 𝔸 :=
  ∑ γ, b γ n • holonomy M (U.word γ)

structure Good (e ν w : ℕ) (L C : ℝ) : Prop where
  bound : ∀ᶠ N : ℕ in atTop, ∀ b ∈ U.jets (w * N) N, ∀ γ n, ‖b γ n‖ ≤ exp (C * N)
  upper : ∃ δ > 0, ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ᶠ N : ℕ in atTop, ∀ M : Cochain P (Matrix ι ι ℂ), IsRep e M →
    (∀ i j a c, ‖M i j a c‖ ≤ exp (δ * N)) → ∀ b ∈ U.jets (w * N) N, ∀ c, ∃ y ∈ germs M (pole P · ^ ((ν + 10) * N)),
      ∀ a (n : Fin (w * N)), ‖U.value b M n a c - PowerSeries.coeff n (y a)‖ ≤ exp (-L * N)
  lower : ∃ K : Set ℂ, IsCompact K ∧ Disjoint K P ∧
    ∀ (G V κ : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [DistribMulAction G V] [SMulCommClass G ℂ V] [Fintype κ]
      (v : Module.Basis κ ℂ V) (M : Cochain P G), IsRep e M → ∀ᶠ N : ℕ in atTop, ∀ f : Chart P → ℂ → V, IsSection M f →
      (∀ i : Chart P, ∀ z ∈ i.set ∩ K, ‖f i z‖ ≤ pole P z ^ (ν * N)) → ∃ b : κ → U.W → Fin (w * N) → ℂ, (∀ μ, b μ ∈ U.jets (w * N) N) ∧
        ∀ n : Fin (w * N), ‖((n : ℕ).factorial : ℂ)⁻¹ • iteratedDeriv n (f (.at P 0)) 0 - ∑ μ, ∑ γ, b μ γ n • holonomy M (U.word γ) • v μ‖ ≤ exp (-L * N)

end Universal

structure Orbifold where
  q : ℂ[X]
  P : Finset ℂ
  e : ℕ
  roots (z) : q.eval z = 0 ↔ z ∈ P
  zero : 0 ∉ P
  pos : 0 < e

def Orbifold.solutions (O : Orbifold) {R ι : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R] [Fintype ι] [DecidableEq ι] (S : Sys R ι) (k : ℕ) :
    Set R⟦X⟧ :=
  {y | ∃ j ≤ k * (1 + O.q.natDegree), ∃ a b, (O.q.map (algebraMap ℂ R) : R⟦X⟧) ^ k * y = PowerSeries.X ^ j * S.fund a b}

end PCurvatureTheory
