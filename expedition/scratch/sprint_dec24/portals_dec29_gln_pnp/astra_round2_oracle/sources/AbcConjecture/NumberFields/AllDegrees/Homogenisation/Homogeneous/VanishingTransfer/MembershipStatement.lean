import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.TransferAtPointStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' Rl' tT qT homogenizationDegree kap kH scH homogenisingTowerWeight tau' gam' omH HomogenizeAtWeight homogenisingSubst wEq HomLaws PhiLaws InverseSeriesLaws WittMulBihomogeneous StageDegree
  LargeWeight bK ptNu dehom tFrobeniusPower)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def relVec (ρ : κ → MvPolynomial ι (Witt p)) : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)
def placeVec (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → O (JetTheory.Kb p) fun _ : ι => n :=
  fun j _ => bar p _ _ (X (u j)) ^ g j
end

def RelationDegreeWeightBounds {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R) (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (kap n k τ) a ≤ E i) ∧ E i ≤ (n + 1) * k ^ 3

def ClaimW : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    RelationDegreeWeightBounds n k τ ρ E →
  ∀ i < s, ∀ P ∈ BlockC.newS p n k (relVec p n ρ) τ γ (placeVec p n u g) i,
    homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) (StageDegree n k γ i) ∧
    HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (StageDegree n k γ i) (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P) ∈
      null p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) (homogenisedWeights n k τ u) (gam' k γ)
        (placeVec p n (placeTower s) g) (i + 1)

def RelPhiW : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (kap n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ).toRingHom (relVec p n ρ i)).coeff j =
    (bK (ι := ι) (φ := Unit) (s := s) p (JetTheory.Kb p) n (E i) *
      eval₂ (WittVector.map C) (ptNu p (JetTheory.Kb p) n) (homR (s := s) (kap n k τ) (E i) (ρ i))).coeff j ∧
  dehom (JetTheory.Kb p) n hn ((relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (ptNu p (JetTheory.Kb p) n) (homR (s := s) (kap n k τ) (E i) (ρ i))).coeff j

def RelHomogW : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (kap n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (relVec p n (relH (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ wEq p (JetTheory.Kb p) n k τ (E i * p ^ j)

def RelTransferW : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → RelationDegreeWeightBounds n k τ ρ E →
  ∀ c ∈ null₀ p (JetTheory.Kb p) n k (relVec p n ρ), ∀ A ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k,
    homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ (c * A) ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) (LargeWeight n k) ∧
    HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (LargeWeight n k) (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ (c * A)) ∈
      null₀ p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) * weightedDegreeLE p _ (JetTheory.Kb p) 1 (2 * (LargeWeight n k : ℝ))

def RelTransferOfW : Prop := HomLaws → PhiLaws → InverseSeriesLaws → WittMulBihomogeneous → RelPhiW → RelHomogW → RelTransferW

def PlaceTransferW : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ weightedDegreeLE p _ (JetTheory.Kb p) 1 k,
    homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ (placeVec p n u g j () * A) ∈
      weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) (LargeWeight n k) ∧
    HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ (LargeWeight n k) (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ (placeVec p n u g j () * A)) ∈
      (Submodule.span _ {placeVec p n (placeTower (ι := ι) s) g j ()} ⊔
        null₀ p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u))) * weightedDegreeLE p _ (JetTheory.Kb p) 1 (2 * (LargeWeight n k : ℝ))

def BezoutRelationTermWitt : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ) (j : Fin s),
  ((relVec p n (relH n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      null₀ p (JetTheory.Kb p) n (kH k) (relVec p n (relH n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n),
    α ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧ β ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧ γ ∈ weightedDegreeLE p _ _ 1 (2 * (a + G)) ∧
    1 = tFrobeniusPower p _ n hn ^ a * α + bar p _ _ (X (qT j () 0)) ^ G * β +
      ((relVec p n (relH n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def ClaimNumW : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ), 0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (kap n k τ l : ℝ) ≤ homogenizationDegree n k * τ l + 1 ∧ kap n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (homogenizationDegree n k : ℝ) * γ i + n * k ≤ StageDegree n k γ i ∧ n * k + StageDegree n k γ i ≤ LargeWeight n k ∧ homogenisingTowerWeight n k * StageDegree n k γ i ≤ gam' k γ i) ∧
  4 * LargeWeight n k + 2 * k ≤ kH k

def ClaimOfW : Prop := HomLaws → PhiLaws → RelTransferW → PlaceTransferW → BezoutRelationTermWitt → ClaimNumW → ClaimW

def KillOf : Prop := ClaimW → VanishingTransferAtPoint → HomogenisedVanishingTransfer

end AbcNumberFields.DegreeFree.Homog
