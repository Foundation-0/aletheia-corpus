module
public import AbcConjecture.NumberFields.HeightInequalities.Vojta.Stages.StatementsAtPoint

@[expose] public section

noncomputable section
namespace AbcNumberFields.Extra.Vojta.Stages
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField Module AbcVojtaHyperbolicity AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.V.Rational
open AbcNumberFields.UniformInequality (lh lD)
open AbcNumberFields.V (evalAt)

def ExtendedPointExists : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (k d a E : ℕ)
  (μ : Type) [Fintype μ] [DecidableEq μ] (mon : μ → σ →₀ ℕ) (r : ℝ), 0 < r → ∃ C : ℝ, 0 ≤ C ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ), 0 < ρ → ρ ≤ 1 →
  IntegralPoint den num k ρ J c z τ M →
  (∀ b : μ → 𝓞 F, (∀ i, lh (b i) ≤ r * J) → ∑ i, b i * (mon i).prod (fun j m => z (.inl (e j)) ^ m) = 0 → b = 0) →
  ∃ (x : Extended α β μ → 𝓞 F) (w : ℕ), (∀ l, x (.inl l) = z l) ∧
    (∀ q, eval x (extendedRel (specialize c den) (fun l => specialize c (num l)) e u a E mon q) = 0) ∧
    x (.inr (.inl 1)) = x (.inr (.inl 0)) * evalAt c (z ∘ .inl) den ∧
    x (.inr (.inl 2)) = z (.inl u) ^ a * x (.inr (.inl 1)) ^ E ∧ x (.inr (.inl 3)) = w ∧ 0 < w ∧
    x (.inr (.inl 0)) ≠ 0 ∧ (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det ≠ 0 ∧
    (∀ l, lh (x l) ≤ C * J) ∧ Real.log w ≤ (r + C) * J ∧
    (∀ b j, lh (x (.inr (.inr (.inr (b, j, true))))) ≤ Real.log w - r * J / 2 + C * lD F) ∧
    d * lh (x (.inr (.inl 1))) ≤ lp (Algebra.norm ℤ (x (.inr (.inl 1)))) + C * lD F ∧
    lh (x (.inr (.inl 1)) * evalAt c (z ∘ .inl) den * x (.inr (.inl 3)) *
      (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))))).det) ≤ C * J ∧
    ∀ q, ((extendedRel (specialize c den) (fun l => specialize c (num l)) e u a E mon q).totalDegree : ℝ) ≤ C ∧
      ∀ m, lh ((extendedRel (specialize c den) (fun l => specialize c (num l)) e u a E mon q).coeff m) ≤ C * ρ * J

def ExtendedPointExistsOf : Prop :=
  HouseLaws → ShortMultiplesO → SpecializeBound → BalancedMultiple → EvalSpecialize → ExtendedPointExists

def StagesFromParts : Prop := HouseLaws → CalcOWide → StagesAlgebraAtPoint → SpecializeBound →
  ExtendedPointExists → FormOfRelation → DenBarNeZero → CoeffZeroNeZero → EvalSpecialize → Stages

theorem stagesOf_of (form : FormOfRelation) (coeff : CoeffZeroNeZero) (relMap : ExtendedRelMap)
    (balanced : BalancedMultipleOf) (evalSpec : EvalSpecialize) (denBar : DenBarNeZero)
    (atPoint : StagesAlgebraAtPointOf) (point : ExtendedPointExistsOf) (parts : StagesFromParts) : StagesOf :=
  fun laws wide algebra short bound prescribed =>
    parts laws wide (atPoint algebra coeff relMap evalSpec) bound
      (point laws short bound (balanced laws prescribed) evalSpec) form denBar coeff evalSpec

end AbcNumberFields.Extra.Vojta.Stages
