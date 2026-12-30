module
public import AbcConjecture.NumberFields.UniformBoundedness.Defs
public import AbcConjecture.NumberFields.UniformBoundedness.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def BinaryFormZero : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    Distinct x → (∀ k, eval (x k) D = 0) → D = 0

def FormsRelPrime : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ), IsRelPrime (f.form 0) (f.form 1)

def CoprimeProportional : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : RatMap F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def CoprimeProportionalOf : Prop := FormsRelPrime → CoprimeProportional

def KernelDescent : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def CoeffsInSubfield : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : RatMap F δ), (∀ t : F, f.IsPreperiodic ![t, 1] → t ∈ E) →
    ¬ f.CountLe (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def CoeffsInSubfieldOf : Prop :=
  LiftNeZero → IsPreperiodicLift → BinaryFormZero → CoprimeProportional → KernelDescent → CoeffsInSubfield

end AbcNumberFields.UniformBound
