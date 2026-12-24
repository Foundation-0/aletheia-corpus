/- Reading edition
Defines Jacobian derivation determinants, regularity of functions at divisorial
valuations, special linear containment, affine solution sets, and the two explicit
Ackermann-type height bound statements for sections and finite sets.
-/

import P.Arithmetic.E.ExplicitHeightTransferStatements

noncomputable section

namespace ArithmeticCore.EffectiveSectionBounds

open MvPolynomial NumberField Module Height V.SchemeSetting2 V.Vojta HeightTransfer2

variable {M : ℕ}

def jacobianDet8 (X : ImportedHeightTransferSite M) (u : Fin X.n → X.K) : X.K := (Matrix.of fun i j => X.D j (u i)).det

def Regular2 (X : ImportedHeightTransferSite M) (m : ℕ) (f : X.K) : Prop := ∀ O : ValuationSubring X.K, IsDivisorial2 ℚ X.n O →
  ∃ u : Fin X.n → X.K, (∀ l, u l ∈ O) ∧ jacobianDet8 X u ≠ 0 ∧ f / jacobianDet8 X u ^ m ∈ O

def HasCommonRegularMultiplier (X : ImportedHeightTransferSite M) (m : ℕ) : Prop := ∃ q : X.K, q ≠ 0 ∧ ∀ i, Regular2 X m (X.x i * q)

def affineSolutionSet (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ) (F : Type) [Field F] :
    Set (Fin (M + 1) → F) := {z | z 0 = 1 ∧ (∀ P ∈ E, aeval z P = 0) ∧ aeval z ρ ≠ 0}

variable (G : ℕ → ℕ)

def SectionHeightBound : Prop := ∀ (g M r N m k : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (p : Fin N → MvPolynomial (Fin (M + 1)) ℤ) (X : ImportedHeightTransferSite M) (q : X.K), Data2 g B e p → X.Size2 g → m + k ≤ g →
  (∃ j, aeval X.x (B j) ≠ 0) → q ≠ 0 → (∀ i, X.CoordinateDomination B m k (aeval X.x (p i) * q)) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), Specialises2 X.x y →
    Exceptional2 (G g) (y ∘ X.T) ∨ logHeight (fun i => aeval y (p i)) ≤ m * count2 B e y +
      (k + 1 / (g + 1) : ℝ) * logHeight y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def FiniteSetHeightBound : Prop := ∀ (g M : ℕ) (E : Set (MvPolynomial (Fin (M + 1)) ℤ)) (ρ : MvPolynomial (Fin (M + 1)) ℤ),
  M ≤ g → (∀ P ∈ E, Bounded2 g P) → (∀ (F : Type) [Field F] [NumberField F], (affineSolutionSet E ρ F).Finite) →
  (∀ X : ImportedHeightTransferSite M, 2 ≤ X.n → X.x ∈ affineSolutionSet E ρ X.K → ∃ m ≤ g, HasCommonRegularMultiplier X m) →
  ∀ (F : Type) [Field F] [NumberField F], ∀ y ∈ affineSolutionSet E ρ F,
    logHeight y ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def ExplicitInequalities2 : Prop := (SectionHeightBound fun g => ack 18 (g + 5)) ∧ FiniteSetHeightBound fun g => ack 20 (g + 5)

end ArithmeticCore.EffectiveSectionBounds
