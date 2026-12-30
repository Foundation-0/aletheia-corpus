import AbcConjecture.NumberFields.AllDegrees.BinaryForms
import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def letterEmb (r : ℕ) : BinaryForm.Letter r → FormLetter r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def formPlace (r : ℕ) : ℕ → FormLetter r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def formExp (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => leadExp s l m
  | _ + 1 => stageExp 1 q s l m κ 1

def rootForm {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def OneCopyAlg : Prop :=
  ∀ q s l m κ r k : ℕ, RootCertificate q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → sizeBound 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : Witt p) (θ : Fin q → Witt p) (s₀ n₀ M : Witt p), IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : FormLetter r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, bar p (fun _ : FormLetter r => m + 1) (JetTheory.Kb p) (X (.inl 0) ^ E) ∈
        nullOver p (m + 1) k (formRelation r (leadPow q m) (rootForm g₀ θ) s₀ n₀ M) (formPlace r)
          (formExp q s l m κ) τ (stageSize 1 q r s l m κ (τ ∘ letterEmb r)) 2

end AbcNumberFields.DegreeFree.Form
