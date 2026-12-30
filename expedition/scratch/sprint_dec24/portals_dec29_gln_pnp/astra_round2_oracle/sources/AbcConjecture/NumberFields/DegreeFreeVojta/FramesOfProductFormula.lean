import AbcConjecture.NumberFields.DegreeFreeVojta.Main
import AbcConjecture.NumberFields.DegreeFreeVojta.LargeDiscriminantProductFormula
import AbcConjecture.NumberFields.Vojta.Charts.Statement
import AbcConjecture.NumberFields.UniformHeightBounds.Frames

noncomputable section
namespace AbcNumberFields.Free
open AbcFoundations MvPolynomial NumberField Height Module AbcVojtaHyperbolicity V V.Types
open AbcNumberFields.SharpDiscriminant.Core (Model)

def UniformiserInField : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ),
  finrank ℚ F = d → 0 < A → (Function.support n).Finite →
  (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : 𝓞 F) (S : Finset (FinitePlace F)), u ≠ 0 ∧ ht (u : F) ≤ C * (1 + ∑ᶠ w, n w + Real.log |(discr F : ℝ)|) ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ 2 * (∑ᶠ w, n w) / A
def UniformiserInFieldOf : Prop := Approximation → FiniteValues → UniformiserInField

def ClassChoiceFree : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B)
  (l D c W A : ℕ), 0 < A → ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B), finrank ℚ F = d → (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → Class Φ B s) (b' : FinitePlace F → Class Φ B s),
      (∀ j, ht (u j : F) ≤ C * (1 + ∑ f, logHeight₁ (v f) + Real.log |(discr F : ℝ)|)) ∧
      (∀ w, (a' w).Admissible l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).Admissible l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + 1) ≤
        orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a' b'
def ClassChoiceFreeOf : Prop :=
  LocalSizes → FiniteValues → UniformiserInField → LocalClass → HeightNat → ClassChoiceFree

def ClassFormulaFree : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e M : ℕ,
    ∀ (𝒞 : Set (Class Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → HasClassForms 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → Class Φ B s) (b : FinitePlace F → Class Φ B s),
          1 ≤ ρ * J → Real.log |(discr F : ℝ)| ≤ C' * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 →
          (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J + M * Real.log |(discr F : ℝ)| ≤ orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b →
          HasRelation e (r * J) t
def ClassFormulaFreeOf : Prop :=
  Taylor.ClassFamily → ClassCover → LocalSizes → (ProductLinear fun _ _ _ => True) → ClassFormulaFree

def ModelFrameInequalityDegreeFree : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → ModelHolds 𝓜 I → ModelComplete 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ, ∀ d : ℕ, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 ≤ ρ * J →
          Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 → (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            frameSum (fun β => (v (𝓜.ph β))⁻¹) (fun β i => v (𝓜.fr β i)) a b → HasRelation e (r * J) t
def ModelFrameInequalityDegreeFreeOf : Prop :=
  ModelForms → ClassFormulaFree → AdmissibleFinite → ClassChoiceFree → Slow.FrameSumLe → ModelFrameInequalityDegreeFree

def FieldFrameInequalityDegreeFree : Prop := ∀ (X : Fibration), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, logJac X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e M : ℕ,
      ∀ d : ℕ, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : Point X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J + M * Real.log |(discr F : ℝ)| ≤
            frameSum (fun β => z.val (logJac X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          HasRelation e (c * J) fun i => z.val (X.T i)
def FieldFrameInequalityDegreeFreeOf : Prop := FrameModel.ModelExists → ModelFrameInequalityDegreeFree → FieldFrameInequalityDegreeFree

def FrameLinear : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.logJacobian (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ (G : Finset P.K) (M : ℕ), ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : Point P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        frameSum (fun β => z.val (P.logJacobian (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + M * Real.log |(discr F : ℝ)| + C
def FrameLinearOf : Prop := DualExists → Contraction → FieldFrameInequalityDegreeFree → FrameLinear

def VojtaLinearOf : Prop := FrameLinear → VojtaLinear
def GaussLinearOf : Prop := Family.PlacesWithPoles → FrameLinear →
  ∃ (e B : ℕ → ℕ) (C : ℕ → ℕ → ℕ), Family.GaussBound True Set.univ e (fun n _ => B n) C

end AbcNumberFields.Free
