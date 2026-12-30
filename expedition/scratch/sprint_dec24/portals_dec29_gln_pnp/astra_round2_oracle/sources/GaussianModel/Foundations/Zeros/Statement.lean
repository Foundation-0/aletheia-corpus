import Mathlib

noncomputable section
namespace GaussianFoundations.Statement
open Complex ComplexConjugate

def factorAtInfinity (a : ℝ → ℂ) (s : ℂ) : ℂ :=
  exp (∫ ξ in Set.Ioi (0 : ℝ), a ξ * ((s - 1) * exp (-ξ) + (exp (-s * ξ) - exp (-ξ)) / ξ) / (1 - exp (-2 * ξ)))

def factorAt (a : ℝ → ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  exp (∑' j : ℕ+, a ((j : ℕ) * Real.log p) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s))

structure IsLFunction {n : ℕ} (U : ℕ → Matrix (Fin n) (Fin n) ℂ) (N r : ℕ) (F : ℂ → ℂ) : Prop where
  hasProd (s : ℂ) : 1 < s.re →
    HasProd (fun p : {p : ℕ // p.Prime ∧ N ≤ p} => (1 - (p.1 : ℂ) ^ (-s) • U p.1).det⁻¹) (F s / (s - 1) ^ r)
  holomorphic : DifferentiableOn ℂ F {s | 0 < s.re}
  riemann (s : ℂ) : 0 < s.re → F s = 0 → s.re = 1 / 2
  completed : ∃ (a : ℝ → ℂ) (Q : ℝ) (ε : ℂ) (Λ : ℂ → ℂ), Measurable a ∧ (∀ ξ, ‖a ξ‖ ≤ n) ∧ 0 < Q ∧ ‖ε‖ = 1 ∧
    (∀ s : ℂ, 0 < s.re → Λ s = s ^ r * Q ^ s * factorAtInfinity a s * (∏ p ∈ N.primesBelow, factorAt a p s) * F s) ∧
    Differentiable ℂ Λ ∧ (∀ δ > (0 : ℝ), ∃ C : ℝ, ∀ s, ‖Λ s‖ ≤ C * Real.exp (‖s‖ ^ (1 + δ))) ∧
    ∀ s, Λ s = ε * conj (Λ (1 - conj s))

def HasLFunctions {G : Type*} [Group G] [TopologicalSpace G] (N : ℕ) (g : ℕ → G) : Prop :=
  ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ),
    ∃ F, IsLFunction (fun p => π (g p)) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F

end GaussianFoundations.Statement
