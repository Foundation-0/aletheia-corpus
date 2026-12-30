module
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix MvPolynomial

def NullMapSeparates (g M : ℕ) : Prop :=
  ∀ τ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ → Siegel τ' → NullProportional M τ τ' →
    ∃ γ, InNullStabilizer M γ ∧ τ' = siegelAction γ τ

def NullStabilizerFree (g M : ℕ) : Prop :=
  ∀ (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    InNullStabilizer M γ → Siegel τ → siegelAction γ τ = τ → γ = 1 ∨ γ = -1

def NullConeSmooth (g M : ℕ) [NeZero M] : Prop :=
  (∃ s, IsHalfTransversal s ∧ nullTransversalProduct (g := g) M s ∉ nullIdeal g M) ∧
    ∀ s, IsHalfTransversal s →
      Algebra.Smooth ℂ
        (Localization.Away (Ideal.Quotient.mk (nullIdeal g M) (nullTransversalProduct M s)))

def SmoothNullCone : Prop :=
  ∀ g : ℕ, 1 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ 4 ∣ M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    NullMapSeparates g M ∧ NullStabilizerFree g M ∧
      (haveI : NeZero M := ⟨hM.ne'⟩; NullConeSmooth g M)

def SiegelActionSiegel : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      (siegelActionDenom γ τ).det ≠ 0 ∧ Siegel (siegelAction γ τ)

def SiegelActionMul : Prop :=
  ∀ (g : ℕ) (γ δ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → δ ∈ symplecticGroup (Fin g) ℤ → Siegel τ →
      siegelAction (γ * δ) τ = siegelAction γ (siegelAction δ τ) ∧
        siegelAction (-γ) τ = siegelAction γ τ

def SiegelFixedFiniteOrder : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (τ : Matrix (Fin g) (Fin g) ℂ),
    γ ∈ symplecticGroup (Fin g) ℤ → Siegel τ → siegelAction γ τ = τ →
      ∃ k : ℕ, 0 < k ∧ γ ^ k = 1

def FiniteOrderCongruentOne : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (γ : Matrix ι ι ℤ) (n k : ℕ), 3 ≤ n → 0 < k →
    γ ^ k = 1 → CongruentOne n γ → γ = 1

def NullStabilizerCongruent (g M : ℕ) : Prop :=
  ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, InNullStabilizer M γ →
    CongruentOne 3 γ ∨ CongruentOne 3 (-γ)

def ThetaConstantLineHolomorphic : Prop :=
  ∀ (g M : ℕ) (c : Characteristic g M) (τ Δ : Matrix (Fin g) (Fin g) ℂ), Δ.IsSymm →
    DifferentiableOn ℂ (fun t : ℂ => thetaConstant M (τ + t • Δ) c) {t | Siegel (τ + t • Δ)}

def NullIdealPrime : Prop :=
  ∀ g M : ℕ, (nullIdeal g M).IsPrime

def NullIdealPrimeOf : Prop :=
  ThetaConstantLineHolomorphic → NullIdealPrime

def KummerRootEtale : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (w : B) (u : A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) → IsUnit u →
      algebraMap A B u = w ^ k → Algebra.adjoin A {w} = ⊤ → Algebra.Etale A B

def KummerCoverEtale : Prop :=
  ∀ (A B : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B]
    [Algebra A B] (ι : Type) [Finite ι] (w : ι → B) (u : ι → A) (k : ℕ),
    Function.Injective (algebraMap A B) → IsUnit (k : A) →
      (∀ i, algebraMap A B (u i) = w i ^ k) → Ideal.span (Set.range u) = ⊤ →
      (∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i) →
      Algebra.adjoin A (Set.range w) = ⊤ → Algebra.Etale A B

def KummerCoverOfRoot : Prop :=
  KummerRootEtale → KummerCoverEtale

end AbcNumberFields.ThetaHeights
