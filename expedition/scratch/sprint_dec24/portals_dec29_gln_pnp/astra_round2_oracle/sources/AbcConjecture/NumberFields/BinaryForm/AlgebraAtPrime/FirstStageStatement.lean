module
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.TaylorExpansion
public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.HigherStagesStatement
public import AbcConjecture.NumberFields.BinaryForm.LevelZero

@[expose] public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def oneCap (q r s l m κ : ℕ) : ℕ := sizeBound 1 q r s l m κ / 16

def oneRelations (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (Letter r) (WittVector p K) :=
  relation (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def BetaSide : Prop := InverseTower → WittDegree → RootExpansion → LowDiv → LowSumDegree → BarDivDegree →
  PartialFractions →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : O K (constDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ formClass p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (levelWeight p (constDepth 2 (m + 1))) N₀ →
    ∃ Pt : O K (depOne r m),
      barVar p K r m Letter.numer ^ aExp q s l m * ev K _ (pointAB p K r m) P -
          barVar p K r m Letter.beta ^ betaExp r s l m * Pt ∈
        relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) *
          weightedDegreeLE p (depOne r m) K 1 (oneCap q r s l m κ : ℝ) ∧
      Pt ∈ weightedDegreeLE p (depOne r m) K 1 (oneCap q r s l m κ : ℝ) ∧
      ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
        Pt ∈ weightedDegreeLE p (depOne r m) K τ
          ((aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta)

def PsiSide : Prop := InverseTower → WittDegree → RootExpansion → LowDiv → ProductDiv → PartialFractions →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : O K (constDepth 2 (m + 1))) (N₀ : ℕ),
    P ∈ formClass p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (levelWeight p (constDepth 2 (m + 1))) N₀ →
    ev K _ (pointAB p K r m) P ∈
      (Submodule.span K {bar p (depOne r m) K (partGain K r) ^ leadExp s l m} ⊔
          relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M)) *
        weightedDegreeLE p (depOne r m) K 1 (oneCap q r s l m κ : ℝ)

def OneCopyFirst : Prop := ClassIsobaric → BetaSide → PsiSide → BarRelMem →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    bar p _ K h ∈ formClassO p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (Pt A : Fin n → O K (depOne r m)),
      barVar p K r m Letter.numer ^ aExp q s l m *
            bar p (depOne r m) K (aeval ![X Letter.numer, X Letter.denom] h) -
          ∑ j, barVar p K r m Letter.beta ^ betaExp r s l m * Pt j * A j ∈
        relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M) *
          weightedDegreeLE p (depOne r m) K 1 (2 * oneCap q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weightedDegreeLE p (depOne r m) K 1 κ ∧ Pt j ∈ weightedDegreeLE p (depOne r m) K 1 (2 * oneCap q r s l m κ : ℝ) ∧
        (∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
          Pt j ∈ weightedDegreeLE p (depOne r m) K τ
            ((aExp q s l m + degBound s l m) * pointWeight q r τ - betaExp r s l m * τ Letter.beta)) ∧
        Pt j ∈ (Submodule.span K {barVar p K r m Letter.lead ^ leadExp s l m} ⊔
            relIdealOne p K r m k (oneRelations p K r (leadPow q m) g₀ θ s₀ n₀ M)) *
          weightedDegreeLE p (depOne r m) K 1 (2 * oneCap q r s l m κ : ℝ)

def FirstStage : Prop := OneCopyFirst → ClassIsobaric → BetaSide → PsiSide → BarRelMem → CopyMapFacts →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : LocalData p (JetTheory.Kb p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (JetTheory.Kb p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      bar p _ (JetTheory.Kb p) (h i) ∈
        formClassO p (JetTheory.Kb p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : Letter r → ℝ, (∀ x, 0 ≤ τ x) →
    bar p (depConj d r m) _ (stageForm (JetTheory.Kb p) d r (aExp q s l m) (stageExp d q s l m κ) h δ 0) ∈
      (stageSpace p (JetTheory.Kb p) d r m k (L.relations r (leadPow q m)) τ (stageSize d q r s l m κ τ)
          (stageExp d q s l m κ) 1 ⊔
        relIdealConj p (JetTheory.Kb p) d r m k (L.relations r (leadPow q m))) *
      weightedDegreeLE p (depConj d r m) _ 1 ((sizeBound d q r s l m κ / 2 : ℕ) : ℝ)

end AbcNumberFields.BinaryForm.AlgebraAtPrime
