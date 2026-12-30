import AbcConjecture.NumberFields.AllDegrees.WittCalculus.RecursionStatements
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.AdicPoints
import AbcConjecture.NumberFields.GridTemplates.Stages

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded.Over
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Calc UniformInequality
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

variable [Size]

def RelStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : Mon (fun _ : κ => n)) (A : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) (DA : ℝ),
      3 * thC k s * N < deg p 1 B → A ∈ weightedDegreeLE p _ _ 1 DA → k * deg p 1 B + DA < N →
      InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Gam κ n i ⊓ RelationTowerWord κ n)
        (emb (κ := κ) (φ := Unit) (s := s) p n
          (ev (JetTheory.Kb p) (fun _ : κ => n) (relPt p n ρ) (monomial B 1)) * A)

def PlaceStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : O (JetTheory.Kb p) (templateDepth ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * thC k s) * N < E → A ∈ weightedDegreeLE p _ _ 1 DA → k * (E : ℝ) + DA < N →
      InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)
        (Gam κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + thC k s)))
        (emb (κ := κ) (φ := Unit) (s := s) p n (bar p _ _ (X (pl i))) ^ E * A)

def CopyStage : Prop := IndexLocal → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (N : ℝ),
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


def AlgStage : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → Large ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι Unit s k) (N : ℝ),
    IndexFitsDatum x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (mC k s (i + 1) N) → O (JetTheory.Kb p) (fun _ : ι => n)),
      (∀ a, P a ∈ newS p n k (relPt p n ρ) τ γ (fun j (_ : Unit) => bar p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : O (JetTheory.Kb p) (templateDepth ι κ Unit n s), R ∈ weightedDegreeLE p _ _ (towerIndicator (StageTowers κ i)) (muC k s (i + 1) * N) →
        R ∈ weightedDegreeLE p _ _ 1 (nuC k s (i + 1) * N) →
        InWord p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (Kw κ n x i)
          ((∏ a, emb (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def AlgOfLeaves : Prop := IndexLocal → C9c → DegStage → RelStage → PlaceStage → CopyStage → AlgStage

def RecStage : Prop := MirrorRules → IndexLocal → GridSpanWith Size.grid → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → Large ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (x : Idx ι Unit s k) (N : ℝ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → Gap x dq →
    E.RulesFor (gridTemplate ι κ Unit n s k x) (relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)) dp (1 / (Size.sz k : ℝ)) →
    ∀ i : Fin s, relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord κ n i) (Kw κ n x i) ≤ rB k s i / Size.sz k

def EndStage : Prop := MirrorRules → MirrorEnd → IndexLocal → GridSpanWith Size.grid → AlgStage → RecStage → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → Large ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι Unit s k) (N : ℝ)
    (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    Size.sz k < p → (Size.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → Gap x dq →
    E.RulesFor (gridTemplate ι κ Unit n s k x) (relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)) dp (1 / (Size.sz k : ℝ)) →
    IndexFitsDatum x (fun j _ => g j) τ γ → KillsAt p n s k z ρ pl g τ γ

def TemplateOnePlace : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : Idx ι Unit s k),
  OnePlace (gridTemplate ι κ Unit n s k x)

def AdicValuesAdmissibleOfFit : Prop := SlowAtGrid → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → Large ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : Idx ι Unit s k),
    (((Q + 1) * Size.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ logNorm (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * Size.sz k : ℕ) : ℝ) * (lh (y l) - e l * Real.log q) ≤ J) →
    (∀ i, SlowOver k ((Q + 1) * Size.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → IndexFitsDatum x (fun j _ => g j) τ γ →
    ValuesAdic (gridTemplate ι κ Unit n s k x) Q J q M (templateNumerator (s := s) (k := k) n y ρ pl)
      (templateExponent (s := s) (k := k) n e pl)

end AbcNumberFields.BlockC.Gridded.Over
