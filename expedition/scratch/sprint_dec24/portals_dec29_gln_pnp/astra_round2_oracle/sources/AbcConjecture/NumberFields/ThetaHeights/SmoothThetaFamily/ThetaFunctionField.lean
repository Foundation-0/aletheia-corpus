module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsNormBounds.Charts
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ThetaStatements
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Torus

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField MeasureTheory

def RealizeIndependentAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
        ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
          (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ), Siegel τ' →
          (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
          ∀ (n : ℕ) (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ), c ≠ 0 →
            (∀ᵐ z, ∑ j, c j * thetaRealize s τ' σ ε ρ ((r j : thetaFunctionField hM ρ) : F) z = 0) →
              ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
                ∑ j, e j * r j = 0

def ThetaFieldAlgebraicInL (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → ThetaRelationsDefinedOver L i τ M →
      (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
          k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))

def ThetaFieldConstantsAtOf : Prop :=
  ThetaAnalytic → AnalyticZeroSetNull →
    ∀ (g M : ℕ) (hM : 0 < M), RealizeIndependentAt g M hM → ThetaFieldAlgebraicInL g M hM →
      ThetaFieldConstantsAt g M hM

def ThetaRelationsOverL (g M : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        thetaRelations ℂ (RingHom.id ℂ) τ M ≤
          Ideal.map (MvPolynomial.map i) (thetaRelations L i τ M)

def ThetaRelationsOverLLevels : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ThetaRelationsOverL g M

def ThetaFormsBound : Prop :=
  ∀ (g N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < N → 0 < k → Siegel τ →
    Module.finrank ℂ (Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Characteristic g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (thetaFunctionVector N τ z) G}) ≤ (k * N ^ 2) ^ g

def TwistedRelationsPrime : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ), Siegel τ →
      (twistedThetaRelations ℂ (RingHom.id ℂ) τ M σ ε).IsPrime

def TwistedRelationsPrimeOf : Prop :=
  ThetaAnalytic → TwistedRelationsPrime

def TwistedRelationsTrdeg : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ), 1 ≤ g → 2 ≤ M → 2 ∣ M → Siegel τ → (∀ c, ε c ≠ 0) →
      (∃ v : Fin (g + 1) →
          MvPolynomial (Characteristic g M) ℂ ⧸ twistedThetaRelations ℂ (RingHom.id ℂ) τ M σ ε,
        AlgebraicIndependent ℂ v) ∧
      ∀ v : Fin (g + 2) →
          MvPolynomial (Characteristic g M) ℂ ⧸ twistedThetaRelations ℂ (RingHom.id ℂ) τ M σ ε,
        ¬ AlgebraicIndependent ℂ v

def TwistedRelationsTrdegOf : Prop :=
  ThetaAnalytic → ThetaQuasiPeriodic → ThetaMapImmersionEven → ThetaFormsBound →
    TwistedRelationsTrdeg

def AbsolutelyPrimeTransfer : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ι : Type) [Fintype ι]
    (P : Ideal (MvPolynomial ι L)) (i s : L →+* ℂ),
      (Ideal.map (MvPolynomial.map i) P).IsPrime → (Ideal.map (MvPolynomial.map s) P).IsPrime

def PrimeEqOfTrdeg : Prop :=
  ∀ (ι : Type) [Fintype ι] (P Q : Ideal (MvPolynomial ι ℂ)) (n : ℕ), P.IsPrime → Q.IsPrime →
    P ≤ Q → (∃ v : Fin n → MvPolynomial ι ℂ ⧸ Q, AlgebraicIndependent ℂ v) →
    (∀ v : Fin (n + 1) → MvPolynomial ι ℂ ⧸ P, ¬ AlgebraicIndependent ℂ v) → P = Q

def ThetaFieldAlgebraicInLOf : Prop :=
  TwistedRelationsPrime → ∀ (g M : ℕ) (hM : 0 < M), ThetaFieldAlgebraicInL g M hM

def RealizeIndependentAtOf : Prop :=
  ThetaAnalytic → AnalyticZeroSetNull → TwistedRelationsPrime → TwistedRelationsTrdeg →
    AbsolutelyPrimeTransfer → PrimeEqOfTrdeg → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      RealizeIndependentAt g M hM

def RealizeIndependentAtZero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), RealizeIndependentAt 0 M hM

def RealizeIndependentOf : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → RealizeIndependentAt g M hM) →
    ThetaRelationsOverLLevels → RealizeIndependent

end AbcNumberFields.ThetaHeights
