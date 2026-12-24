/- Reading edition
States that regular root data yields a tangent vector for the cover equations at the
evaluation point, and that its minors equal an explicit product of inverse roots and
inverse differences xᵢ − ζ.
-/

module
public import P.Arithmetic.W.WeightedCopyFamilyCoordinates

@[expose] public section

noncomputable section

namespace ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily

open MvPolynomial NumberField Height Module ArithmeticCore.ReciprocalDifferenceHeights ArithmeticCore.V.Vojta

def RootDifferenceSystemSizeBound : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded2 s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (CoverCoordIdx k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded2 g (coverEquations (n := n) T E i)

def exists_tangent_of_regular : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), IsRegularSystemAt T E ρ → ∃ v, IsTangentData (coverEquations T E) (coverPoint T ρ x) v

def tangent_minor_formula : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : MainCoordIdx k n T → CoverCoordIdx k n T → L), IsRegularSystemAt T E ρ →
    IsTangentData (coverEquations T E) (coverPoint T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      tangentLogMinor (coverPoint T ρ x) v (weightedCopyIndex T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i,
          (x i - prependZero ρ (a i))⁻¹

def CoverPointHeightSumBound : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (coverPoint T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + rootHeightSum2 ρ) + n * (k + 2) * finrank ℚ L

end ArithmeticCore.ReciprocalDifferenceHeights.ExplicitInequalities2.WeightedCopyFamily
