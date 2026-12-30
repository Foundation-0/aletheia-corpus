module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame
open Polynomial NumberField Height Module

def HeightControl : Prop := ∀ M : ℕ, 3 ≤ M → ∃ A : ℝ, ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Monic → f.natDegree = M → f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, shapeHeight f ≤ η →
    pointHeight f 0 ≤ η → pointHeight f 1 ≤ η →
      (∀ i, logHeight₁ (f.coeff i) ≤ A * (finrank ℚ F + η)) ∧
        ∀ t : F, f.eval t ≠ 0 → logHeight₁ t ≤ A * (finrank ℚ F + η + pointHeight f t)

def GlobalFrame : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (f : F[X]), f.Monic → f.natDegree = a * N → f.Separable → ∀ t y : F, y ^ N = f.eval t → y ≠ 0 →
    (∀ i : Fin (a * N + 4), unitVal f t y i ≠ 0) → (∀ i : Fin (a * N + 4), logDerivVal N f t y i ≠ 0) →
      ∃ (p : InfinitePlace F → Fin (a * N + 4)) (q : FinitePlace F → Fin (a * N + 4)),
        (∀ w, IsGood N f w → w (unitVal f t y (q w)) = 1) ∧
        slope N (a * N) * pointHeight f t ≤
          ∑ v : InfinitePlace F, v.mult * Real.log (v (logDerivVal N f t y (p v))) +
            ∑ᶠ w : FinitePlace F, Real.log (w (logDerivVal N f t y (q w))) + C * finrank ℚ F

def FewLargePoints (𝒟 : Set ℕ) : Prop := ∀ N a : ℕ, 2 ≤ N → 3 ≤ a * (N - 1) → ∃ k : ℕ, ∀ d ∈ 𝒟, ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ f : F[X], f.Monic → f.natDegree = a * N →
    f.Separable → f.eval 0 ≠ 0 → f.eval 1 ≠ 0 → ∀ η : ℝ, shapeHeight f ≤ η → pointHeight f 0 ≤ η →
      pointHeight f 1 ≤ η → ∀ W : Finset F, (∀ t ∈ W, t ∈ powerAbscissas N f ∧ η ≤ pointHeight f t ∧
        C * (1 + Real.log |(discr F : ℝ)|) < pointHeight f t) → W.card ≤ k

def FewLargePointsOfGlobalFrame : Prop := HeightControl → GlobalFrame → ∀ 𝒟 : Set ℕ, Weak 𝒟 → FewLargePoints 𝒟

end AbcNumberFields.CurveCount.Frame
