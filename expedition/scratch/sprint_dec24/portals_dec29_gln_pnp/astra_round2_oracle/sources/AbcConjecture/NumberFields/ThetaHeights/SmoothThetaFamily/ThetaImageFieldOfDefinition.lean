module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField

def StabilizerRelations : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
      InNullStabilizer M γ → Siegel τ →
        thetaRelations ℂ (RingHom.id ℂ) (siegelAction γ τ) M = thetaRelations ℂ (RingHom.id ℂ) τ M

def ComplexAutFixedField : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (x : ℂ),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → φ x = x) → x ∈ Set.range i

def AutStableIdealDescends : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (ι : Type) [Fintype ι]
    (I : Ideal (MvPolynomial ι ℂ)),
    (∀ φ : ℂ ≃+* ℂ, (∀ a, φ (i a) = i a) → ∀ P ∈ I, P.map (φ : ℂ →+* ℂ) ∈ I) →
      I ≤ Ideal.map (MvPolynomial.map i) (Ideal.comap (MvPolynomial.map i) I)

def AutStableIdealDescendsOf : Prop :=
  ComplexAutFixedField → AutStableIdealDescends

def NullVectorNonzeroLevels : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → thetaConstant M τ ≠ 0

def NullVectorNonzeroLevelsOf : Prop :=
  NullClassNonzero → NullVectorNonzeroLevels

def ThetaRelationsOverLOf : Prop :=
  NullVectorNonzeroLevels →
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ConjugateThetaAt g M hM) →
    (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → NullMapSeparates g M) →
    StabilizerRelations → AutStableIdealDescends → ThetaRelationsOverLLevels

end AbcNumberFields.ThetaHeights
