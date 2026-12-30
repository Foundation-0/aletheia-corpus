import AbcConjecture.NumberFields.AllDegrees.WittPointCorrespondence
import AbcConjecture.NumberFields.Effective.Correspondence.MainStatement

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Words.WittPointDictionary
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets AbcFoundations.WittJets.AutomorphicFormDictionary AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (ResData)

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (p : ℕ) [Fact p.Prime]

def unitFrame : G.BlockVariableName dep → G.BlockVariableName dep → Witt p := fun α => Pi.single α 1

variable {dep p} [NeZero p] {W : ResData p} {n : ℕ}

def pointSteps (ξ : CombOver W n) (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)) (z : ι → Witt p) (T : Finset ι) (a : ℝ) :
    W.M.Sub Unit :=
  atomValue ξ E (unitFrame dep p) 1 ⟨z, chi (above dep T), 0, a⟩
end Frame

section Constants
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def DictionaryAtWittPoint (n k : ℕ) (s : Scale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (ζ : Comb W n) (ξ : CombOver W n) (σ : ℝ) (l : ℝ≥0)
    {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : G.BlockVariableName dep → A → Witt p) {V : Type}
    (y : V → ι → Witt p), Continued ζ ξ (σ ^ 2) l → Unif (fun ω α => Z α ω) → IsFrame (Matrix.of w) → σ₀ ≤ σ →
    σ ^ 3 ≤ p → v₀ ≤ baseLength ξ Z w σ s ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) → x'.All (Letter.IsBoundedAdmissibleLetter k) →
      wordSize₂ x + wordSize₂ x' ≤ k →
      |ValLat.rel (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (wordValue ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        baseLength ξ Z w σ s * relDim p dep (s.N * σ) y x x'| ≤ 1 / k * baseLength ξ Z w σ s

def DictionaryAtUnitFrame (n k : ℕ) (s : Scale) (v₀ σ₀ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResData p) (ζ : Comb W n) (ξ : CombOver W n) (σ : ℝ) (l : ℝ≥0)
    (E : G.BlockVariableName dep → NameSampleSpace → ZMod (p ^ n)) {V : Type} (y : V → ι → Witt p), Continued ζ ξ (σ ^ 2) l →
    Unif (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
    v₀ ≤ baseLength ξ E (unitFrame dep p) σ s ∧ ∀ x x' : LatticeWord (Letter ι V), x.All (Letter.IsBoundedAdmissibleLetter k) →
      x'.All (Letter.IsBoundedAdmissibleLetter k) → wordSize₂ x + wordSize₂ x' ≤ k →
      |ValLat.rel (wordValue ξ E (unitFrame dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
          (wordValue ξ E (unitFrame dep p) σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
        baseLength ξ E (unitFrame dep p) σ s * relDim p dep (s.N * σ) y x x'| ≤
        1 / k * baseLength ξ E (unitFrame dep p) σ s
end Constants

def CoreAt : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.EffectiveCorrespondence.nb dep : ℝ) + 1) * ε ≤ 1 → E.EffectiveCorrespondence.dictionaryConst (E.EffectiveCorrespondence.nb dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : Par, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.Ok (blockOrder₂ dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (Spx (WittPolynomials.Var dep) P.N)) →
  DictionaryAtWittPoint dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

def CoreAtUnit : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι →
  (∀ l, 0 < dep l ∧ dep l ≤ n) → 1 ≤ k →
  ∀ (ε : ℝ) (hε : 0 < ε), ε ≤ 1 → 100 * ((E.EffectiveCorrespondence.nb dep : ℝ) + 1) * ε ≤ 1 → E.EffectiveCorrespondence.dictionaryConst (E.EffectiveCorrespondence.nb dep) * k * ε ≤ 1 / k →
  ∀ (A ρ v₀ σ₀ : ℝ) (hA : 0 < A), 0 < v₀ →
  (∀ σ, σ₀ ≤ σ → ∃ P : Par, P.A = A * σ ∧ P.N = ε / A * σ ∧ P.R = ρ * σ ∧ P.ε = ε ∧ P.Ok (blockOrder₂ dep) (σ ^ 2) ∧
    v₀ ≤ P.r * volume.real (Spx (WittPolynomials.Var dep) P.N)) →
  DictionaryAtUnitFrame dep n k ⟨A, ε, hA, hε⟩ (v₀ / 2) (max σ₀ (max 2 (|ρ + ε * (ε / A)| + 2)))

end AbcNumberFields.DegreeFree.Words.WittPointDictionary
