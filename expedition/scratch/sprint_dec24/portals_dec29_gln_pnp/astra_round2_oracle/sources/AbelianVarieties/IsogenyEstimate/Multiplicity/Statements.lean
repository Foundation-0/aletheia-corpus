import Mathlib
import AbelianVarieties.IsogenyEstimate.Defs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

open MvPolynomial

noncomputable section

def BracketMatrix {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def BracketMatrixGeneric : Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing k) := BracketMatrix (VariableA k) (cY k)

def V : Fin 3 → Derivation k (FiveVariablePolynomialRing k) (FiveVariablePolynomialRing k) := ![e k, h k, ff k]

def indexPQR : Fin 3 → Fin 5 := ![2, 3, 4]

def VectorFieldMatrix : Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing k) := Matrix.of fun m i => V k m (X (indexPQR i))

end Ring

def coefficientwiseDerivation (δ : Derivation ℚ (FiveVariablePolynomialRing ℚ) (FiveVariablePolynomialRing ℚ)) (u : PowerSeries (FiveVariablePolynomialRing ℚ)) : PowerSeries (FiveVariablePolynomialRing ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def ExpDerivationSeries (b : FiveVariablePolynomialRing ℚ) : PowerSeries (FiveVariablePolynomialRing ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def ConnectionMatrixSeq : ℕ → Matrix (Fin 3) (Fin 3) (FiveVariablePolynomialRing ℚ)
  | 0 => 1
  | j + 1 => (ConnectionMatrixSeq j).map (D ℚ) + ConnectionMatrixSeq j * BracketMatrixGeneric ℚ

def Psi : Matrix (Fin 3) (Fin 3) (PowerSeries (FiveVariablePolynomialRing ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ConnectionMatrixSeq j m k

def M1a : Prop := ∀ (k : Type) [CommRing k] (b : FiveVariablePolynomialRing k), D k (e k b) - e k (D k b) = cY k * h k b

def M1b : Prop := ∀ (k : Type) [CommRing k] (b : FiveVariablePolynomialRing k),
  D k (h k b) - h k (D k b) = -2 * VariableA k * e k b + 2 * cY k * ff k b

def M1c : Prop := ∀ (k : Type) [CommRing k] (b : FiveVariablePolynomialRing k), D k (ff k b) - ff k (D k b) = -(VariableA k * h k b)

def M1d : Prop := ∀ (k : Type) [CommRing k], (VectorFieldMatrix k).det = 24 * D2 k

def M1e : Prop := ∀ (k : Type) [CommRing k], D k (r0 k) = -2 * VariableA k * (2 * VariableL k - 1) * r0 k

def M1f : Prop :=
  Psi.map (PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ)) =
    Psi.map (coefficientwiseDerivation (D ℚ)) + Psi * (BracketMatrixGeneric ℚ).map (PowerSeries.C (R := FiveVariablePolynomialRing ℚ))

def M1g : Prop := Psi.map (PowerSeries.derivative (R := FiveVariablePolynomialRing ℚ)) = (BracketMatrixGeneric ℚ).map ExpDerivationSeries * Psi

def M1h : Prop := ∀ (k : Fin 3) (b : FiveVariablePolynomialRing ℚ),
  coefficientwiseDerivation (V ℚ k) (ExpDerivationSeries b) = ∑ m : Fin 3, Psi m k * ExpDerivationSeries (V ℚ m b)

def M1i : Prop :=
  PowerSeries.coeff 0 (Psi 0 2) = 0 ∧ PowerSeries.coeff 1 (Psi 0 2) = 0 ∧
    PowerSeries.coeff 2 (Psi 0 2) = VariableA ℚ ^ 2

def M1 : Prop := M1a ∧ M1b ∧ M1c ∧ M1d ∧ M1e ∧ M1f ∧ M1g ∧ M1h ∧ M1i

section Setting

variable {kap K : Type*} [Field kap] [Field K] [Algebra kap K]

def BracketMatrixAtPoint (l : K) : Matrix (Fin 3) (Fin 3) K := BracketMatrix (IsogenyEstimate.a l) (1 / 2)

def Setting (s : K) (dd : Derivation kap K K) (l : K) : Prop :=
  Transcendental kap s ∧ Module.Finite (IntermediateField.adjoin kap {s}) K ∧
    dd l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def nab (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => dd (n i) - dd l * Matrix.mulVec (BracketMatrixAtPoint l) n i

def nablaWronskian (dd : Derivation kap K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, nab dd l n, nab dd l (nab dd l n)] : Fin 3 → Fin 3 → K) j i

def IsDerivationDefectVector (d : Derivation kap K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (indexPQR i)) =
    d (y 0) * aeval y (D ℤ (X (indexPQR i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (indexPQR i)))

end Setting

def M2 : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (s : K) (dd : Derivation kap K K) (l l' : K), Setting s dd l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map dd = dd l' • (BracketMatrixAtPoint l' * Ψ) - dd l • (Ψ * BracketMatrixAtPoint l) → Ψ 0 2 = 0

def M3 : Prop :=
  ∀ (kap K : Type) [Field kap] [CharZero kap] [Field K] [Algebra kap K]
    (s : K) (dd : Derivation kap K K) (l : K), Setting s dd l →
    ∀ n : Fin 3 → K, n ≠ 0 → (nablaWronskian dd l n).det ≠ 0

end

end IsogenyEstimate.M
