/- Reading edition
Defines formal Taylor coefficients from iterated operators, associated Hankel
determinants, directional resultants, families of elimination polynomials, and translation
invariance.
-/

module
public import P.Arithmetic.F.FunctionFieldGenusAndPlaces
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial

section Flow
variable {A : Type} [Field A] {g : ℕ}

def iteratedDerivations (D : Fin g → A → A) {m : ℕ} (a : Fin m → Fin g) (f : A) : A := (List.ofFn a).foldr (fun b x => D b x) f

def taylorCoeff3 (D : Fin g → A → A) (f : A) (m : ℕ) : MvPolynomial (Fin g) A :=
  MvPolynomial.C ((m.factorial : A)⁻¹) *
    ∑ a : Fin m → Fin g, (∏ i, MvPolynomial.X (a i)) * MvPolynomial.C (iteratedDerivations D a f)

def taylorSeries4 (D : Fin g → A → A) (f : A) : PowerSeries (MvPolynomial (Fin g) A) := PowerSeries.mk (taylorCoeff3 D f)

def normalizedProductValue (t : Fin g → A) (κ : Fin g) : A := (∏ j, ((((κ : ℕ) + 1 : ℕ) : A) - t j)) / ∏ j, (-t j)

def taylorHankelDet2 (D : Fin g → A → A) (f : A) (n : ℕ) : MvPolynomial (Fin g) A :=
  (Matrix.of fun i j : Fin n => taylorCoeff3 D f ((i : ℕ) + j + 1)).det

end Flow

section AuxiliaryElimination
variable {k : Type} [Field k] {g : ℕ}

def shiftAlongDirection (v : Fin g → k) (H : MvPolynomial (Fin g) k) : (MvPolynomial (Fin g) k)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) H

def directionalResultant (n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  resultant (shiftAlongDirection v H₁) (shiftAlongDirection v H₂) n n

def eliminationResultants {l : ℕ} (n : ℕ) (v : Fin g → k) (H₁ : MvPolynomial (Fin g) k) (H : Fin l → MvPolynomial (Fin g) k) :
    Fin (n * l) → MvPolynomial (Fin g) k :=
  fun κ => directionalResultant n v H₁ (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j)

def scalarExtensionSubspace (Ω : Type) [Field Ω] [Algebra k Ω] (W : Submodule k (Fin g → k)) : Submodule Ω (Fin g → Ω) :=
  Submodule.span Ω ((fun w : Fin g → k => fun i => algebraMap k Ω (w i)) '' (W : Set (Fin g → k)))

def IsTranslationInvariant (H : MvPolynomial (Fin g) k) (w : Fin g → k) : Prop :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H = H

end AuxiliaryElimination

end ArithmeticCore.HankelDeterminantsAndCurves
