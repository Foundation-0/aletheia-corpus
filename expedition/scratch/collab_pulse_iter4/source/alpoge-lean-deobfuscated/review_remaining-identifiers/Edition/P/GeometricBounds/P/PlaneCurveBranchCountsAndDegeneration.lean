/- Reading edition
Defines weighted plane curve families, local branch counts, exceptional degenerations and
conditions relating cusp charts and growth along adapted lifts to tower estimates.
-/

import P.GeometricBounds.M.MonodromyTowerHypotheses

noncomputable section

open Set Filter Topology Metric Polynomial

namespace ArithmeticCore.MilnorWood2

abbrev BelowDiagonalPairs (k : ℕ) : Type := {p : Fin (k + 1) × Fin k // p.1 * k + p.2 * (k + 1) < k * (k + 1)}

abbrev WeightedPlaneAndMonicCoefficients (k d : ℕ) : Type := (BelowDiagonalPairs k → ℂ) × (Fin d → ℂ)

def monicPolyOfCoeffs {d : ℕ} (b : Fin d → ℂ) : ℂ[X] := X ^ d + ∑ i : Fin d, C (b i) * X ^ (i : ℕ)

namespace WeightedPlaneAndMonicCoefficients
variable {k d : ℕ} (u : WeightedPlaneAndMonicCoefficients k d)

def F (T : ℂ) : ℂ[X] := X ^ k - C (T ^ (k + 1)) + ∑ p : BelowDiagonalPairs k, C (u.1 p * T ^ (p.1.1 : ℕ)) * X ^ (p.1.2 : ℕ)

def scale_transfer_props (κ : ℂ) (u : WeightedPlaneAndMonicCoefficients k d) : WeightedPlaneAndMonicCoefficients k d :=
  (fun p => κ ^ (k * (k + 1) - (p.1.1 * k + p.1.2 * (k + 1))) * u.1 p, fun i => κ ^ (k * (d - i)) * u.2 i)

def separableRootLocus (O : Set ℂ) : Set (ℂ × ℂ) := {z | z.1 ∈ O ∧ (u.F z.1).Separable ∧ (u.F z.1).IsRoot z.2}

def HasLocalBranchCount (β : ℂ) (n : ℕ) : Prop :=
  ∀ᶠ r in 𝓝[>] (0 : ℝ), Nat.card (ConnectedComponents (u.separableRootLocus (ball β r \ {β}))) = n

def HasTotalMultiplicity (β : ℂ) : Prop := ∃ n, u.HasLocalBranchCount β n ∧ (monicPolyOfCoeffs u.2).rootMultiplicity β + n = k

def MatchedGenerated : Prop := ∀ β, u.HasTotalMultiplicity β

def Good : Prop := u.MatchedGenerated ∧ (monicPolyOfCoeffs u.2).Separable

def IsFrame2 (u : ℂ → WeightedPlaneAndMonicCoefficients k d) (β : ℂ) (b : ℂ × ℂ × ℂ → Fin k → ℂ) : Prop := ∃ χ : ℂ × ℂ → ℂ,
  ContinuousAt χ (0, β) ∧ χ (0, β) ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), (∀ z ∈ (u s).separableRootLocus univ, AnalyticAt ℂ b (s, z)) ∧
    (∃ M, ∀ z ∈ (u s).separableRootLocus (ball β 1), ‖b (s, z)‖ ≤ M) ∧ ∀ T, ((u s).F T).Separable →
      (Matrix.of fun a a' => (((u s).F T).roots.map fun Y => b (s, T, Y) a * b (s, T, Y) a').sum).det =
        (monicPolyOfCoeffs (u s).2).eval T * χ (s, T) ^ 2

def HasSeparatedExceptionalFiber (u : ℂ → WeightedPlaneAndMonicCoefficients k d) : Prop := ∃ β n, (∀ β' ≠ β, (u 0).HasTotalMultiplicity β') ∧ (u 0).HasLocalBranchCount β n ∧
  (monicPolyOfCoeffs (u 0).2).rootMultiplicity β + n = d + 1 ∧ ∀ b, IsFrame2 u β b → ∃ c > (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ z ∈ (u 0).separableRootLocus (ball β r \ {β}), ∀ z' ∈ (u 0).separableRootLocus (ball β r \ {β}), z'.1 = z.1 →
      z' ∉ connectedComponentIn ((u 0).separableRootLocus (ball β r \ {β})) z → c ≤ ‖b (0, z') - b (0, z)‖

def importedIsModel (y : ℂ → WeightedPlaneAndMonicCoefficients k d) (N : ℕ) (e : ℤ) (u : ℂ → WeightedPlaneAndMonicCoefficients k d) : Prop := 0 < N ∧ AnalyticAt ℂ u 0 ∧
  ∃ H : ℂ × ℂ → WeightedPlaneAndMonicCoefficients k d, ∀ᶠ s in 𝓝[≠] (0 : ℂ), (∀ l, ContinuousAt H (s, l) ∧ (H (s, l)).MatchedGenerated) ∧
    {l | ¬(H (s, l)).Good}.Finite ∧ H (s, 0) = y (s ^ N) ∧ H (s, 1) = scale_transfer_props (s ^ e) (u s) ∧ (u s).Good

end WeightedPlaneAndMonicCoefficients

def BranchedDomain.ControlsDegenerations {X : Type} [TopologicalSpace X] {n k d : ℕ} (U : BranchedDomain X n) (y : X → WeightedPlaneAndMonicCoefficients k d) (ψ θ : X → ℝ) :
    Prop := ∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e u, WeightedPlaneAndMonicCoefficients.importedIsModel (y ∘ σ) N e u ∧ ¬WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u ∧ HasLogGrowth σ ψ (e / N) ∧
      (HasLogGrowth σ θ 0 ↔ e = 0 ∧ (u 0).MatchedGenerated)

def BranchCountFromCuspCharts : Prop := ∀ (k d : ℕ) (u : WeightedPlaneAndMonicCoefficients k d) (X : Type) [TopologicalSpace X] (C : BranchedDomain X 1) (f : X → ℂ)
  (l : ℕ) (β : Fin l → Option ℂ) (e : Fin l → ℕ) (σ : Fin l → ℂ → X) (r : ℝ), 0 < k → C.IsFiniteCover → C.HasCuspCharts β e σ r →
  ContinuousOn f C.Ω → (∀ᶠ T in cofinite, BijOn f (C.stableLead fun _ => T) ((u.F T).rootSet ℂ)) → ∀ b,
    u.HasLocalBranchCount b (if MvPolynomial.eval (fun _ => b) C.Δ = 0 then Finset.card {i | β i = some b} else k)

def TowerBoundsFromAdaptedLiftGrowth : Prop := ∀ (n k d : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n) (y : X → WeightedPlaneAndMonicCoefficients k (d + 2))
  (ψ θ : X → ℝ), 0 < k → k ≤ d + 2 → IsPreconnected U.Ω → Continuous y → (∀ x, (y x).Good) → U.ControlsDegenerations y ψ θ →
    ∃ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U ψ ∧ A.TrivialMonodromyIffZeroSlope U θ

end ArithmeticCore.MilnorWood2
