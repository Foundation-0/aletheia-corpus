import AbcConjecture.NumberFields.AllDegrees.BinaryForms.LocalAlgebra.TaylorStatement
import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.FirstStageStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.DegreeFree
open AbcNumberFields.BinaryForm (formClass formClassO aExp betaExp leadExp leadPow degBound sizeBound)
open AbcNumberFields.BinaryForm.AlgebraAtPrime (InverseTower WittDegree LowSumDegree ClassIsobaric levelWeight oneCap)
open AbcNumberFields.BinaryForm (PartialFractions)
open AbcFoundations.WittJets.PrimeClasses (ex)

def partGain (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (Letter r) K := ∏ j, X (Letter.part j) ^ (ex r j - 1)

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
          weightedDegreeLE p (depOne r m) K 1 (4 * oneCap q r s l m κ : ℝ)

end AbcNumberFields.DegreeFree.Form.FormLocalAlgebra
