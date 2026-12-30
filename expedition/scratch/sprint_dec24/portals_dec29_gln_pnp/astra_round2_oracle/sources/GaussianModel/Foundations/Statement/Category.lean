import Mathlib

noncomputable section
namespace GaussianFoundations.Statement
open CategoryTheory Limits MonoidalCategory MeasureTheory

class Numbers (C : Type) where
  rank : C → ℝ
  degree : C → ℝ
  slopes : C → Measure ℝ

export Numbers (rank degree slopes)

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {W : C}

def IsBundle (E : C) : Prop := ∀ T : Subobject E, rank (T : C) = 0 → T = ⊥

def IsSubbundle (Y : Subobject W) : Prop := IsBundle (cokernel Y.arrow)

def IsConstant (E : C) : Prop := IsBundle E ∧ ∀ᵐ s ∂slopes E, s = 0

variable (C) in
class Rules [SymmetricCategory C] : Prop where
  rank_nonneg (E : C) : 0 ≤ rank E
  rank_add {S : ShortComplex C} : S.ShortExact → rank S.X₂ = rank S.X₁ + rank S.X₃
  degree_add {S : ShortComplex C} : S.ShortExact → degree S.X₂ = degree S.X₁ + degree S.X₃
  length_pos {E : C} : rank E = 0 → ¬IsZero E → 0 < degree E
  exists_torsion (E : C) : ∃ T, IsGreatest {T : Subobject E | rank (T : C) = 0} T
  right_exact (E : C) : PreservesFiniteColimits (tensorLeft E)
  left_exact {E : C} : IsBundle E → PreservesFiniteLimits (tensorLeft E)
  bundle_unit : IsBundle (𝟙_ C)
  bundle_tensor {E F : C} : IsBundle E → IsBundle F → IsBundle (E ⊗ F)
  rank_tensor {E : C} (F : C) : IsBundle E → rank (E ⊗ F) = rank E * rank F
  degree_tensor {E : C} (F : C) : IsBundle E → degree (E ⊗ F) = rank E * degree F + rank F * degree E
  slopes_mass {E : C} : IsBundle E → slopes E .univ = .ofReal (rank E)
  slopes_moment {E : C} : IsBundle E → Integrable id (slopes E) ∧ ∫ s, s ∂slopes E = degree E
  slopes_max {E : C} (w : ℝ) : IsBundle E →
    IsGreatest (.range fun Y : Subobject E => degree (Y : C) + w * rank (Y : C)) (∫ s, max (s + w) 0 ∂slopes E)
  slopes_tensor {E F : C} : IsBundle E → IsBundle F → slopes (E ⊗ F) = slopes E ∗ slopes F
  exists_constant {r : ℝ} : 0 ≤ r → ∃ E : C, IsConstant E ∧ rank E = r

def twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : Subobject W := imageSubobject ((I.arrow ⊗ₘ Y.arrow) ≫ (λ_ W).hom)

variable (C) in
structure Twists (P : Type) where
  O : P → ℝ → Subobject (𝟙_ C)
  length (p) {Δ} : 0 < Δ → rank (cokernel (O p Δ).arrow) = 0 ∧ degree (cokernel (O p Δ).arrow) = Δ
  add (p) {Δ Δ'} : 0 < Δ → 0 < Δ' → twist (O p Δ) (O p Δ') = O p (Δ + Δ')
  sup {p q Δ Δ'} : p ≠ q → 0 < Δ → 0 < Δ' → O p Δ ⊔ O q Δ' = ⊤

def height (Y : Subobject W) : ℝ := -degree (Y : C)

def distance (Y Y' : Subobject W) : ℝ := rank ((Y ⊔ Y' : Subobject W) : C) - rank ((Y ⊓ Y' : Subobject W) : C)

def Twists.distance {P : Type} (τ : Twists C P) (p : P) (Δ : ℝ) (Y Y' : Subobject W) : ℝ :=
  let X := Y ⊔ twist (τ.O p Δ) ⊤
  let X' := Y' ⊔ twist (τ.O p Δ) ⊤
  (degree ((X ⊔ X' : Subobject W) : C) - degree ((X ⊓ X' : Subobject W) : C)) / Δ

end GaussianFoundations.Statement
