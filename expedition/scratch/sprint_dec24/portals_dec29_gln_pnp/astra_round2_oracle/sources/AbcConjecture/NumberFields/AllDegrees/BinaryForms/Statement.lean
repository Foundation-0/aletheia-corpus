import AbcConjecture.NumberFields.AllDegrees.BinaryForms.Defs
import AbcConjecture.NumberFields.BinaryForm.NumberField.Statement

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Form
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial NumberField AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm

def RelationMap : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (r K : ℕ) (G : MvPolynomial (Fin 2) R) (s₀ n₀ M : R) (i : Fin 5),
    map f (formRelation r K G s₀ n₀ M i) = formRelation r K (map f G) (f s₀) (f n₀) (f M) i

def RelationSize : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q r K : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (s₀ n₀ M : 𝓞 F) (o : ℝ), 2 ≤ r →
    G.IsHomogeneous q → 0 ≤ o → (∀ c, lh (G.coeff c) ≤ o) → r * lh s₀ ≤ o → lh n₀ ≤ o → lh M ≤ o →
    ∀ i, (formRelation r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 ∧
      ∀ c, lh ((formRelation r K G s₀ n₀ M i).coeff c) ≤ 2 * o

def HouseFacts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x y : 𝓞 F), lh (x * y) ≤ lh x + lh y ∧ logNorm x ≤ lh x

def BarPowerNe : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (z : ι → Witt p) (a : ι) (E : ℕ), 0 < n → IsUnit (z a) →
    ev (JetTheory.Kb p) (fun _ : ι => n) z (bar p (fun _ : ι => n) (JetTheory.Kb p) (X a ^ E)) ≠ 0

def ShearDiscData : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q j : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (B : ℝ), 1 ≤ q → G.IsHomogeneous q →
    Squarefree (map (algebraMap (𝓞 F) F) G) → eval ![0, 1] (shearForm j G) ≠ 0 → 0 ≤ B →
    (∀ i, lh ((shearForm j G).coeff i) ≤ B) →
    ∃ (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), Δ₀ ≠ 0 ∧
      u * affinePart (shearForm j G) + w * Polynomial.derivative (affinePart (shearForm j G)) = Polynomial.C Δ₀ ∧
      lh Δ₀ ≤ 8 * q ^ 2 * (B + 1)

def RootsOne : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] (σ : 𝓞 F →+* Witt p) (q : ℕ)
    (G : MvPolynomial (Fin 2) (𝓞 F)) (Δ₀ : 𝓞 F) (u w : Polynomial (𝓞 F)), 1 ≤ q → G.IsHomogeneous q →
    u * affinePart G + w * Polynomial.derivative (affinePart G) = Polynomial.C Δ₀ → IsUnit (σ (eval ![0, 1] G)) →
    IsUnit (σ Δ₀) → ∃ θ : Fin q → Witt p, Function.Injective (fun v => (θ v).coeff 0) ∧
      map σ G = rootForm (σ (eval ![0, 1] G)) θ

def formSize (s : ℕ) (mf kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  calcSize s (mf (lenParam s q n)) (kf (lenParam s q n)) 1 q n

def formBound (B : ℕ → ℕ) (s : ℕ) (mf kf : ℕ → ℕ) (q n : ℕ) : ℕ :=
  100 * (q + maxOrder q n) ^ 5 * (3 * aExp q s (lenParam s q n) (mf (lenParam s q n)) + 9 + B (formSize s mf kf q n)) +
    B (formSize s mf kf q n)

def FormGlue : Prop :=
  FormDataExists → OneCopyAlg → ThresholdLaws → ∀ (B : ℕ → ℕ) (s : ℕ) (mf kf : ℕ → ℕ) (q n : ℕ), 3 ≤ q →
    RootCertificateWith q s mf kf → CalcOneWith B → FormPolylogAt q (1 / (n + 1)) (formBound B s mf kf q n)

def FormGlueOf : Prop :=
  RelationMap → RelationSize → HouseFacts → BarPowerNe → ShearDiscData → RootsOne → FormGlue

end AbcNumberFields.DegreeFree.Form
