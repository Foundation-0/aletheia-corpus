module
public import AbcConjecture.NumberFields.SuperellipticCurves.ShapeHeight.Statements

@[expose] public section

noncomputable section
namespace AbcNumberFields.CurveCount.Frame.Heights
open Polynomial NumberField Height Module AbcNumberFields.CurveCount.Frame

def formHeight {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  shapeHeight (C (f.eval t)⁻¹ * reflect M (taylor t f))

def shapeRadius {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((depressedPolynomial g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def NormalFormM : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ powerAbscissas N f → s₂ ∈ powerAbscissas N f → s₃ ∈ powerAbscissas N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          moebius (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            shapeHeight g = formHeight (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (powerAbscissas N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ powerAbscissas N f, t ≠ s₁ →
                φ t ∈ powerAbscissas N g ∧ pointHeight g (φ t) = formHeight (a * N) f t

end AbcNumberFields.CurveCount.Frame.Heights
