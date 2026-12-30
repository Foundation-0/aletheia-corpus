import AbcConjecture.NumberFields.AllDegrees.WittCalculus.LocalAlgebraStatements
import AbcConjecture.NumberFields.AllDegrees.WittCalculus.GridStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Calc
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField BlockC
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

def RecStage : Prop := MirrorRules → IndexLocal → GridSpan → CountExceedsError → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (x : Idx ι Unit s k) (N : ℝ) (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → Gap x dq →
    E.RulesFor (indexedTemplate ι κ Unit n s k x) (relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)) dp (1 / (szC k : ℝ)) →
    ∀ i : Fin s, relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl) (TruePointWord κ n i) (Kw κ n x i) ≤ rB k s i / szC k

def EndStage : Prop := MirrorRules → MirrorEnd → IndexLocal → GridSpan → AlgStage → RecStage → CountExceedsError → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → Witt p) (ρ : κ → MvPolynomial ι (Witt p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Idx ι Unit s k) (N : ℝ)
    (dp : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    szC k < p → (szC k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → Gap x dq →
    E.RulesFor (indexedTemplate ι κ Unit n s k x) (relDim p (templateDepth ι κ Unit n s) N (pointVal (s := s) (k := k) n z ρ pl)) dp (1 / (szC k : ℝ)) →
    IndexFitsDatum x (fun j _ => g j) τ γ → KillsAt p n s k z ρ pl g τ γ

end AbcNumberFields.DegreeFree.Calc
