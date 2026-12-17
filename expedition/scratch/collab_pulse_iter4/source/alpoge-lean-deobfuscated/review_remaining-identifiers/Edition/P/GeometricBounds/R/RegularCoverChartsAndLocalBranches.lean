/- Reading edition
Defines covering charts characterizing regular functions by algebra evaluations and local
branch parametrizations with positive ramification indices summing to the covering degree.
-/

import P.GeometricBounds.P.PlaneCurveChartAndRegularityConditions

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure RegularPlaneModel (φ f : B) (b : Fin k → B) (u : WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends FiberBasisData φ f b u x where
  patchState : (planeCurvePropagation u Δ).IsFiniteCover
  IsCover : DetectsSeparableFibers u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.separableRootLocus univ, h z = x z y) ↔ IsLocallyBoundedRegular u Δ h

structure HasLocalBranchCharts (u : WeightedPlaneAndMonicCoefficients k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ puncturedRootDisc (e i) r, σ i s ∈ u.separableRootLocus univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.separableRootLocus (ball β r), ∃! p : ι × ℂ, p.2 ∈ puncturedRootDisc (e p.1) r ∧ σ p.1 p.2 = z
  hDiff27 : ∀ h, (planeCurvePropagation u Δ).IsRegularAlong h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (puncturedRootDisc (e i) r)

end ArithmeticCore.MilnorWood2.LaurentBasics
