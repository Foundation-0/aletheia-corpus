/- Reading edition
Defines plane presentations with marked points, their scaling and degeneration conditions,
and a criterion relating logarithmic growth along parameter curves to tower data.
-/

import P.GeometricBounds.P.PlaneCurveBranchCountsAndDegeneration

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.StepBounds

abbrev MarkedPlanePresentation (k d n : ℕ) : Type := WeightedPlaneAndMonicCoefficients k d × (Fin n → ℂ × ℂ)

namespace MarkedPlanePresentation
variable {k d n : ℕ} (u : MarkedPlanePresentation k d n)

def scale_transfer_props (κ : ℂ) (u : MarkedPlanePresentation k d n) : MarkedPlanePresentation k d n :=
  (WeightedPlaneAndMonicCoefficients.scale_transfer_props κ u.1, fun i => (κ ^ k * (u.2 i).1, κ ^ (k + 1) * (u.2 i).2))

def MatchedGenerated : Prop := u.1.MatchedGenerated ∧ Function.Injective u.2

def Good : Prop := u.1.Good ∧ (∀ i, u.2 i ∈ u.1.separableRootLocus univ) ∧ Function.Injective fun i => (u.2 i).1

def ImportedGeneralCase : Prop := u.1.MatchedGenerated → ∀ i, (u.1.F (u.2 i).1).Separable

def HasSeparatedExceptionalFiber (u : ℂ → MarkedPlanePresentation k d n) : Prop := WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber (fun s => (u s).1) ∧ ∀ i, ¬(u 0).1.HasTotalMultiplicity ((u 0).2 i).1

def importedIsModel (y : ℂ → MarkedPlanePresentation k d n) (N : ℕ) (e : ℤ) (u : ℂ → MarkedPlanePresentation k d n) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  (u 0).ImportedGeneralCase ∧ ¬HasSeparatedExceptionalFiber u ∧ ∃ H : ℂ × ℂ → MarkedPlanePresentation k d n, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).MatchedGenerated) ∧ {l | ¬(H (s, l)).Good}.Finite ∧ H (s, 0) = y (s ^ N) ∧
      H (s, 1) = scale_transfer_props (s ^ e) (u s) ∧ (u s).Good

end MarkedPlanePresentation

def HasMarkedModelGrowth {X : Type} [TopologicalSpace X] {m k d n : ℕ} (U : BranchedDomain X m) (y : X → MarkedPlanePresentation k d n)
    (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMeromorphicPuncturedDisk σ →
  (∃ N e u, MarkedPlanePresentation.importedIsModel (y ∘ σ) N e u ∧ HasLogGrowth σ ψ (e / N) ∧ (e = 0 → (u 0).MatchedGenerated → HasLogGrowth σ θ 0)) ∧
  (HasLogGrowth σ θ 0 → ∃ N u, MarkedPlanePresentation.importedIsModel (y ∘ σ) N 0 u ∧ (u 0).MatchedGenerated)

def MarkedModelGrowthToTower : Prop := ∀ (m k d n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X m)
  (y : X → MarkedPlanePresentation k (d + 2) n) (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y →
  (∀ x, (y x).Good) → HasMarkedModelGrowth U y ψ θ → ∃ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U ψ ∧ A.TrivialMonodromyIffZeroSlope U θ

end ArithmeticCore.MilnorWood2.StepBounds
