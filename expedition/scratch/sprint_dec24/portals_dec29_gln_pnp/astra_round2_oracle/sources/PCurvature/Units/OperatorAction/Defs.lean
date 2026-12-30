import PCurvature.Units.UniversalOperator
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

noncomputable section
namespace PCurvatureTheory.Diag.Action
open Matrix
open scoped PowerSeries Polynomial
variable {K S ι κ : Type*} [CommRing K] [CommRing S] [Fintype ι] [Fintype κ] {k s : ℕ}

abbrev Symb (K ι : Type*) [CommRing K] := MvPolynomial (ι ⊕ ι) K

def op : Symb K ι →ₗ[K] Module.End K (MvPolynomial ι K) :=
  (MvPolynomial.basisMonomials _ K).constr K fun m =>
    diffOp K (Finsupp.equivFunOnFinite.symm fun i => m (.inl i)) (Finsupp.equivFunOnFinite.symm fun i => m (.inr i))

variable (k) in
def twist (π : K) : Matrix (Fin k) (Fin k) K := .of fun a b => if (a : ℕ) = b + 1 then π else 0

variable (K k s) in
def create : Matrix (Fin s) (Fin k) (Symb K (Fin k × Fin s)) := .of fun j b => .X (.inl (b, j))

variable (k) in
def loweringSymbolMatrix (π : K) (γ : Fin s → K) : Matrix (Fin k) (Fin s) (Symb K (Fin k × Fin s)) :=
  .of fun a j => .C (if (a : ℕ) = 0 then π * γ j else 0) + .X (.inr (a, j))

def res (B : Matrix (Fin s) (Fin s) K) : Matrix (Fin s) (Fin s) K⟦X⟧ := (scalar _ PowerSeries.X + B.map PowerSeries.C)⁻¹

variable (k) in
def lax (π : K) (γ : Fin s → K) (ρ : Matrix (Fin s) (Fin s) K⟦X⟧) : Matrix (Fin k) (Fin k) (Symb K (Fin k × Fin s))⟦X⟧ :=
  (twist k π).map (fun c => PowerSeries.C (.C c)) +
    (loweringSymbolMatrix k π γ).map PowerSeries.C * ρ.map (PowerSeries.map (MvPolynomial.C : K →+* Symb K (Fin k × Fin s))) * (create K k s).map PowerSeries.C

def ham (π : K) (γ : Fin s → K) (B : Matrix (Fin s) (Fin s) K) (b : Fin k) : Symb K (Fin k × Fin s) :=
  -PowerSeries.constantCoeff ((lax k π γ (res B)).charpoly.coeff b.rev)

def rem (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S) : ℕ → S[X]
  | 0 => 1
  | N + 1 => .X * rem L N - .C ((rem L N).coeff k) * L.charpoly

def grad (L : Matrix (Fin (k + 1)) (Fin (k + 1)) S) : ℕ → Matrix (Fin (k + 1)) (Fin (k + 1)) S
  | 0 => 0
  | N + 1 => L * grad L N + (rem L N).coeff k • 1

def rankOne [Algebra ℚ S] (L : Matrix κ κ S) : Submodule ℚ (S × Matrix κ κ S) :=
  .span ℚ {z | ∃ (n : ℕ) (v w : κ → ℚ), let β := (vecMulVec v w).map (algebraMap ℚ S)
    z = ((β * L).trace ^ n, (n * (β * L).trace ^ (n - 1)) • β)}

end PCurvatureTheory.Diag.Action
