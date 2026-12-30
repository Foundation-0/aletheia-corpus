module
public import AbcConjecture.NumberFields.Vojta.Taylor.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Types
open AbcFoundations AbcFoundations.WittJets.WittPolynomials NumberField Module AbcVojtaHyperbolicity
open AbcNumberFields.SharpDiscriminant.Core (Model)

def HasClassForms {γ Φ B : Type} {s : ℕ} (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (Class Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (JetTheory.Kb p), Satisfies I c →
    ∃ Q : O (JetTheory.Kb p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ weightedDegreeLE p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ weightedDegreeLE p _ _ 1 k ∧ κ.Form 𝓜 l D p n c Q R

def ModelForms : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), ModelHolds 𝓜 I →
    HasClassForms 𝓜 I {κ | κ.Admissible l c W A} l D n k (max k A)

def ClassFormula : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : Model γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    ModelHolds 𝓜 I → ModelComplete 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (Class Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → HasClassForms 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → Class Φ B s) (b : FinitePlace F → Class Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → Satisfies I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → evalAt c t 𝓜.dl ≠ 0 → evalRoot c t ϑ 𝓜.W = 0 →
          (∀ f, evalAt c t 𝓜.dl * v f = evalRoot c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ orderSum (fun κ : Class Φ B s => κ.gain 𝓜 l D v u) a b → HasRelation e (r * J) t

def ModelFormsOf : Prop := UniversalAlgebra → FormOfLocal →
  (∀ (p : ℕ) [Fact p.Prime], AbcNumberFields.SharpDiscriminant.Forms.LocalForms p (JetTheory.Kb p)) → ModelForms

def ClassFormulaOf : Prop :=
  Taylor.ClassFamily → ClassCover → LocalSizes → (ProductFormula fun _ => True) → ClassFormula

def ModelFrameBoundOfClasses : Prop := ModelForms → ClassFormula → AdmissibleFinite → ClassChoice → ModelFrameBound Set.univ

theorem modelFrameBoundOf_of (localForms : ∀ (p : ℕ) [Fact p.Prime], AbcNumberFields.SharpDiscriminant.Forms.LocalForms p (JetTheory.Kb p))
    (family : Taylor.ClassFamily) (universal : UniversalAlgebra) (homogenise : FormOfLocal) (cover : ClassCover)
    (finite : AdmissibleFinite) (sizes : LocalSizes) (values : FiniteValues) (below : PrimeBelow) (loc : LocalClass)
    (height : HeightNat) (unif : UniformiserOf) (choice : ClassChoiceOf) (forms : ModelFormsOf)
    (formula : ClassFormulaOf) (gate : ModelFrameBoundOfClasses) : ModelFrameBoundOf := fun product =>
  gate (forms universal homogenise localForms) (formula family cover sizes product) finite
    (choice sizes values (unif below) loc height)

end AbcNumberFields.V.Types
