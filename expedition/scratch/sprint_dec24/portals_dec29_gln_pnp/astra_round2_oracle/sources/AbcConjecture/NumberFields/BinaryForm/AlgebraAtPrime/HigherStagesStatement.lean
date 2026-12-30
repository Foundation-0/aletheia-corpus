module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.Defs

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def BarRelMem : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m k : ℕ)
    (ρ : Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (j : Fin 5), 1 ≤ k →
    bar p (depOne r m) K (map (twist p K m) (ρ j)) ∈ relIdealOne p K r m k ρ

def CopyMapFacts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m k : ℕ)
    (ρ : Fin d → Fin 5 → MvPolynomial (Letter r) (WittVector p K)) (i : Fin d),
    (relIdealOne p K r m k (ρ i)).map (copyMap p K d r m i).toLinearMap ≤ relIdealConj p K d r m k ρ ∧
    (∀ f : MvPolynomial (Letter r) K,
      copyMap p K d r m i (bar p (depOne r m) K f) = bar p (depConj d r m) K (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : Letter r → ℝ) (x : ℝ) (Q : O K (depOne r m)), Q ∈ weightedDegreeLE p (depOne r m) K τ x →
      copyMap p K d r m i Q ∈ weightedDegreeLE p (depConj d r m) K (fun y => τ y.1) x

def LevelZeroForms : Prop :=
  ∀ (K : Type) [Field K] (d r : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (G : ℕ) (c : K) (i : Fin d),
    h i ≠ 0 → (h i).IsHomogeneous (δ i) → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (Letter r × Fin d) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ i ∧ Q₃.totalDegree ≤ 2 * G + δ i ∧
      C c ^ G * X (Letter.numer, i) ^ δ i =
        binFormAt K d r h i * Q₁ + X (Letter.numer, i) ^ G * Q₂ + bezoutAt K d r c i * Q₃

def StageFormLast : Prop :=
  ∀ (K : Type) [Field K] (d r aPow : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ),
    stageForm K d r aPow E h δ d = ∏ i, X (Letter.numer, i) ^ monoExp d aPow E δ i

end AbcNumberFields.BinaryForm.AlgebraAtPrime
