/- Reading edition
Defines curve charts relating algebra points to polynomial roots, a polynomial detecting
separable fibers, and a local boundedness condition on regular functions.
-/

import P.GeometricBounds.L.LaurentPlaneModelInterface

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure FiberBasisData (φ f : B) (b : Fin k → B) (u : WeightedPlaneAndMonicCoefficients k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : IsPolyBasis φ b
  finite : ∀ T, (algHomFiber φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (algHomFiber φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.separableRootLocus univ, x z φ = z.1 ∧ x z f = z.2

def DetectsSeparableFibers (u : WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def IsLocallyBoundedRegular (u : WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (planeCurvePropagation u Δ).IsRegularFunction h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.separableRootLocus (ball β r), ‖h z‖ ≤ M

end ArithmeticCore.MilnorWood2.LaurentBasics
