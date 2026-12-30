import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.AnnihilationStatement
import AbcConjecture.NumberFields.Effective.Homogenization.StatementLaws

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT kap omH omN HomogenizeAtWeight homogenisingSubst wEq HomLaws PhiLaws)

def EndScale : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n)), F ∈ wEq p (JetTheory.Kb p) n k τ N →
  ∀ (x : Tw' ι Unit s → Witt p) (c : JetTheory.Kb p),
    ev (JetTheory.Kb p) _ (fun l => WittVector.teichmuller p (c ^ omN n k τ l) * x l) F = c ^ N * ev (JetTheory.Kb p) _ x F

def EvalHomOne : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (F : O (JetTheory.Kb p) (fun _ : Tw' ι Unit s => n)) (x : Tw' ι Unit s → Witt p), (x tT).coeff 0 = 1 →
    ev (JetTheory.Kb p) _ x (HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ E F) = ev (JetTheory.Kb p) _ x F

def EndPhi : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : O (JetTheory.Kb p) (fun _ : ι => n)) (x : Tw' ι Unit s → Witt p) (v : Witt p), 0 < n →
    (x tT).coeff 0 = 1 → v * x tT = 1 →
    ev (JetTheory.Kb p) _ x (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P) =
      ev (JetTheory.Kb p) _ (fun l => v ^ kap n k τ l * x (Sum.inl l)) P

def VanishingTransferAtPoint : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : O (JetTheory.Kb p) (fun _ : ι => n)),
  homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P ∈ weightedDegreeLE p _ (JetTheory.Kb p) (omH n k τ) E →
  ∀ (m : Witt p) (z' : Tw' ι Unit s → Witt p), m * z' tT = 1 →
    ev (JetTheory.Kb p) _ z' (HomogenizeAtWeight p (JetTheory.Kb p) n k hn τ E (homogenisingSubst (s := s) (φ := Unit) p (JetTheory.Kb p) n k τ P)) = 0 →
    ev (JetTheory.Kb p) _ (fun l => m ^ kap n k τ l * z' (Sum.inl l)) P = 0

def EndOf : Prop := HomLaws → PhiLaws → EndScale → EvalHomOne → EndPhi → VanishingTransferAtPoint

end AbcNumberFields.DegreeFree.Homog
