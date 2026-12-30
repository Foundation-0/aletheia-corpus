import Mathlib
import AbelianVarieties.IsogenyEstimate.Core
import AbelianVarieties.IsogenyEstimate.Multiplicity.Statements
import AbelianVarieties.IsogenyEstimate.Elimination.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

open MvPolynomial IsogenyEstimate.E IsogenyEstimate.G

noncomputable section

def M1j : Prop := ∀ (k : Fin 3) (j : ℕ), (ConnectionMatrixSeq j).map (V ℚ k) = 0

def M5d : Prop := ∀ b : FiveVariablePolynomialRing ℚ,
  coefficientwiseDerivation (D ℚ) (ExpDerivationSeries b) = PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ) (ExpDerivationSeries b) ∧
    PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ) (ExpDerivationSeries b) = ExpDerivationSeries (D ℚ b)

def M5g : Prop :=
  ∀ (kap K : Type) [Field kap] [Field K] [Algebra kap K] (dd : Derivation kap K K) (l l' : K)
    (n n' : Fin 3 → K), (nablaWronskian dd l n).det ≠ 0 →
    (nablaWronskian dd l n).det • nab dd l' (nab dd l' (nab dd l' n')) =
      (nablaWronskian dd l' n').mulVec ((nablaWronskian dd l n).adjugate.mulVec (nab dd l (nab dd l (nab dd l n)))) →
    (nablaWronskian dd l' n' * (nablaWronskian dd l n)⁻¹).map dd =
      dd l' • (BracketMatrixAtPoint l' * (nablaWronskian dd l' n' * (nablaWronskian dd l n)⁻¹)) -
        dd l • ((nablaWronskian dd l' n' * (nablaWronskian dd l n)⁻¹) * BracketMatrixAtPoint l)

def DerivationCoordExistsUnique : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (D2 ℤ) ≠ 0 → ∃! n : Fin 3 → K, IsDerivationDefectVector d y n

def DerivationCoordMemFrac : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (Kf : Type) [Field Kf] [CharZero Kf]
    (η : Fin 10 → Kf) (d : Derivation ℚ Kf Kf) (i : Fin 10),
    1024 ≤ δ → IsState x z δ ξ lam mu m → GenPt z δ ξ m η → uu z lam m η ≠ 0 →
    i.val < z → IsDual z η d i →
      (∀ n : Fin 3 → Kf, IsDerivationDefectVector d (yAt lam η) n → ∀ k, n k ∈ Fr z δ lam m η 1) ∧
        ∀ n' : Fin 3 → Kf, IsDerivationDefectVector d (genericQ lam η) n' → ∀ k, n' k ∈ Fr z δ lam m η 1

def M4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsState (xOf y q) z δ ξ lam mu m →
    ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf),
    GenPt z δ ξ m η → aeval (yAt lam η) (r0 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → IsDual z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (yAt lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → IsDerivationDefectVector (d i) (yAt lam η) 0) →
      IsogenyEstimate.Core.Leaf y (δ ^ 14)

def M5 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), Good y → Good q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsState (xOf y q) z δ ξ lam mu m →
    ∀ (Kf : Type) [Field Kf] [CharZero Kf] (η : Fin 10 → Kf) (d : Fin 10 → Derivation ℚ Kf Kf),
    GenPt z δ ξ m η → aeval (yAt lam η) (r0 ℤ) = 0 ∧ aeval (genericQ lam η) (r0 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → IsDual z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (yAt lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → Kf,
    IsDerivationDefectVector (d i) (yAt lam η) n → IsDerivationDefectVector (d i) (genericQ lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation Kf (WithTop ℤ)) (π : Kf), IsPrimeVal (κ := initialCoordinateField z η) (η w) nu π →
    0 < nu (tAt lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (gPoly (muE δ) i')) / ((muE δ).factorial : Kf)) ≤
          (((muE δ : ℕ) : ℤ) : WithTop ℤ)

end

end IsogenyEstimate.M
