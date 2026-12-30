module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.HigherStagesStatement

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def StepOfLevelZero : Prop := BarRelMem → CopyMapFacts → LevelZeroForms →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → sizeBound d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : LocalData p (JetTheory.Kb p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (JetTheory.Kb p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    bar p (depConj d r m) _ (stageForm (JetTheory.Kb p) d r (aExp q s l m) (stageExp d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (JetTheory.Kb p)
          {(∏ i, bar p (depConj d r m) (JetTheory.Kb p) (X (Letter.numer, i))) ^ stageExp d q s l m κ (j + 1)} ⊔
        relIdealConj p (JetTheory.Kb p) d r m k (L.relations r (leadPow q m)) ⊔
        Submodule.span (JetTheory.Kb p)
          {bar p (depConj d r m) _ (stageForm (JetTheory.Kb p) d r (aExp q s l m) (stageExp d q s l m κ) h δ j)}) *
      weightedDegreeLE p (depConj d r m) _ 1 ((sizeBound d q r s l m κ / 2 : ℕ) : ℝ)

def StageDegrees : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      bar p (depConj d r m) K (stageForm K d r (aExp q s l m) (stageExp d q s l m κ) h δ j) ∈
          weightedDegreeLE p (depConj d r m) K 1 (sizeBound d q r s l m κ : ℝ) ∧
        bar p (depConj d r m) K (stageForm K d r (aExp q s l m) (stageExp d q s l m κ) h δ j) ∈
          weightedDegreeLE p (depConj d r m) K (fun x => τ x.1) (stageSize d q r s l m κ τ j)

end AbcNumberFields.BinaryForm.AlgebraAtPrime
