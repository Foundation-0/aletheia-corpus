import PCurvature.Units.Defs
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

noncomputable section
namespace PCurvatureTheory.Diag
open Polynomial
open scoped PowerSeries
variable {R ι : Type*} [CommRing R] [Fintype ι] {k s : ℕ}

instance instUniformContinuousConstSMulPadicIntPadicAlgCl {p : ℕ} [Fact p.Prime] : UniformContinuousConstSMul ℤ_[p] (PadicAlgCl p) := ⟨fun c => by
  simpa only [algebraMap_smul] using uniformContinuous_const_smul (X := PadicAlgCl p) (algebraMap ℤ_[p] ℚ_[p] c)⟩

def companion (H : Fin k → R) : Matrix (Fin k) (Fin k) R :=
  .of fun a b => if (a : ℕ) + 1 = k then H b.rev else if (b : ℕ) = a + 1 then 1 else 0

structure IsFund [DecidableEq ι] (A Y : Matrix ι ι R⟦X⟧) : Prop where
  deriv : Y.map (PowerSeries.derivative (R := R)) = A * Y
  initial : Y.map PowerSeries.constantCoeff = 1

def wt (ν : Fin k × Fin s) : ℕ := ν.1 + 1

variable (R) in
def diffOp (a b : ι →₀ ℕ) : Module.End R (MvPolynomial ι R) :=
  (MvPolynomial.basisMonomials ι R).constr R fun m => MvPolynomial.monomial (m - b + a) (∏ i, ((m i).descFactorial (b i) : R))

def Raises (w : ι → ℕ) (ν : ι) (u : R) (T : Module.End R (MvPolynomial ι R)) : Prop :=
  T - u • diffOp R (Finsupp.single ν 1) 0 ∈
    Submodule.span R {T | ∃ a b, Finsupp.weight w a < Finsupp.weight w b + w ν ∧ T = diffOp R a b}

structure Nodes (p : ℕ) [Fact p.Prime] (s : ℕ) where
  c : Fin s → ℤ_[p]
  lead : ℤ_[p][X]
  monic : lead.Monic
  natDegree : lead.natDegree = s
  unit (j) : IsUnit (lead.eval (c j))
  apart : Pairwise fun i j => IsUnit (c i - c j)

namespace Nodes
variable {p : ℕ} [Fact p.Prime] (D : Nodes p s)

def point (j : Fin s) : ℂ_[p] := algebraMap ℤ_[p] ℂ_[p] (D.c j)

def expand (j : Fin s) (P : ℂ_[p][X]) : ℂ_[p]⟦X⟧ :=
  (taylor (D.point j) P : ℂ_[p][X]) * ((taylor (D.point j) (D.lead.map (algebraMap ℤ_[p] ℂ_[p])) : ℂ_[p][X]) : ℂ_[p]⟦X⟧)⁻¹

def basis (j i : Fin s) : ℂ_[p]⟦X⟧ := D.expand j (C (aeval (D.point i) D.lead) * Lagrange.basis Finset.univ D.point i)

def system [Algebra ℂ_[p] R] (l : Fin k × Fin s → R) (j : Fin s) : Matrix (Fin k) (Fin k) R⟦X⟧ :=
  companion fun b => ∑ i, PowerSeries.C (l (b, i)) * (D.basis j i).map (algebraMap ℂ_[p] R)

end Nodes

def HasFrobenius {p : ℕ} [Fact p.Prime] [DecidableEq ι] (Y : Matrix ι ι ℂ_[p]⟦X⟧) : Prop :=
  ∃ g : Matrix ι ι ℂ_[p]⟦X⟧, (∀ a b, GeoSeries (g a b)) ∧ (g.map PowerSeries.constantCoeff).det ≠ 0 ∧
    g * Y = Y.map (PowerSeries.expand p (NeZero.ne p)) * g.map fun f => PowerSeries.C f.constantCoeff

end PCurvatureTheory.Diag
