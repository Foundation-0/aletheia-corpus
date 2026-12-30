module
public import AbcConjecture.NumberFields.SuperellipticCurves.ExplicitBounds.Family.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family

open MvPolynomial NumberField Height Module AbcNumberFields.CurveCount AbcNumberFields.V.EffectiveHeightInequalities

def SystemSize : Prop :=
  ∀ (k n s g : ℕ) (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ),
    (∀ b, Bounded s (E b)) → s ≤ g → 2 ≤ g →
      Fintype.card (Coord k n T) ≤ (k + 3) * (n + 2) ∧ ∀ i, Bounded g (systemEq (n := n) T E i)

def SystemTangent : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L), EtaleAt T E ρ → ∃ v, Tangent (systemEq T E) (systemPoint T ρ x) v

def TangentJacobian : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] (T : Finset (Fin (k + 1))) (E : Fin (k + 1) → MvPolynomial (Fin (k + 1)) ℤ)
    (ρ : Fin (k + 1) → L) (x : Fin n → L) (v : FreeCoord k n T → Coord k n T → L), EtaleAt T E ρ →
    Tangent (systemEq T E) (systemPoint T ρ x) v → ∀ a : Fin n → Fin (k + 2),
      tangentJac (systemPoint T ρ x) v (frameOf T a) = (∏ t : T, (ρ t)⁻¹) * ∏ i, (x i - roots ρ (a i))⁻¹

def CoordinateHeights : Prop :=
  ∀ (k n : ℕ) (L : Type) [Field L] [NumberField L] (T : Finset (Fin (k + 1))) (ρ : Fin (k + 1) → L)
    (x : Fin n → L), ∑ l, logHeight₁ (systemPoint T ρ x l) ≤
      (k + 3) * (n + 1) * (∑ i, logHeight₁ (x i) + moduliHeight ρ) + n * (k + 2) * finrank ℚ L

end AbcNumberFields.CurveCount.SuperellipticExplicitBounds.Family
