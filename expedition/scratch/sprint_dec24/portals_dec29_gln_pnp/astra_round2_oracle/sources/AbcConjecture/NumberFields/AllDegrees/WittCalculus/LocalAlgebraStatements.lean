import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RelativeDimensionStatements
import AbcConjecture.NumberFields.Calculus.LocalAlgebraStatements

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def AlgStage : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι Unit s k) (N : ℝ),
    IndexFitsDatum x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) (fun _ : ι => n)),
      (∀ a, P a ∈ newS p n k (relPt p n ρ) τ γ (fun j (_ : Unit) => bar p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ Unit n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Kw κ n x i)
          ((∏ a, emb (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def RelStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) → szC k < p → (szC k : ℝ) ≤ N →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) (DA : ℝ),
      3 * thC k s * N < deg p 1 B → A ∈ weightedDegreeLE p _ _ 1 DA → k * deg p 1 B + DA < N →
      InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Gam κ n i ⊓ RelationTowerWord κ n)
        (emb (κ := κ) (φ := Unit) (s := s) p n
          (ev (JetTheory.Kb p) (fun _ : κ => n) (relPt p n ρ) (monomial B 1)) * A)

def PlaceStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
    szC k < p → (szC k : ℝ) ≤ N →
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * thC k s) * N < E → A ∈ weightedDegreeLE p _ _ 1 DA → k * (E : ℝ) + DA < N →
      InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)
        (Gam κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + thC k s)))
        (emb (κ := κ) (φ := Unit) (s := s) p n (bar p _ _ (X (pl i))) ^ E * A)

def CopyStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
    szC k < p → (szC k : ℝ) ≤ N →
    ∀ (i : Fin s) (C : O (JetTheory.Kb p) (fun _ : ι => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) (DC DA : ℝ),
      0 < (i : ℕ) → C ∈ weightedDegreeLE p _ _ 1 DC → A ∈ weightedDegreeLE p _ _ 1 DA → DC + DA < N →
      ∃ S : Finset (Mon (fun _ : ι => n)), (∀ J ∈ S, deg p 1 J ≤ 2 * thC k s * N ∧
          embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightedDegreeLE p _ _ 1 DC ∧
          ∀ i' : Fin s, i' < i → embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) ∈
              weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i')) (2 * thC k s * N)) ∧
        InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Gam κ n i) (emb (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, embedCopy (κ := κ) (φ := Unit) p i (D p (JetTheory.Kb p) J C) *
            ev (JetTheory.Kb p) (fun _ : ι => n) (dlt (κ := κ) (φ := Unit) (n := n) p i) (monomial J 1) * A)

def DegStage : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι), 0 < n → 1 ≤ k → (∀ c, (ρ c).totalDegree ≤ k) →
  (∀ j, j < s → emb (κ := κ) (φ := Unit) (s := s) p n (bar p _ _ (X (pl j))) ∈
      weightedDegreeLE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) 1 k) ∧
  ∀ B : Mon (fun _ : κ => n), emb (κ := κ) (φ := Unit) (s := s) p n
      (ev (JetTheory.Kb p) (fun _ : κ => n) (relPt p n ρ) (monomial B 1)) ∈
    weightedDegreeLE p (templateDepth ι κ Unit n s) (JetTheory.Kb p) 1 (k * deg p 1 B)

def AlgOfLeaves : Prop := IndexLocal → CountExceedsError → C9c → DegStage → RelStage → PlaceStage → CopyStage → AlgStage

end AbcNumberFields.DegreeFree.Calc
