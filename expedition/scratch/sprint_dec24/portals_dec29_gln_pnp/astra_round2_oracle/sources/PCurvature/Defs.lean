import PCurvature.Statement.Curvature
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries

structure Sys (R ι : Type*) [CommRing R] where
  q : R[X]
  A : Matrix ι ι R[X]
  unit : IsUnit (q.coeff 0)

def SmallDenominators {R : Type*} [CommRing R] (y : R⟦X⟧) : Prop :=
  ∃ C : ℕ, ∀ n, ∃ D : ℕ, 0 < D ∧ D ≤ C ^ n ∧ ∀ k < n, IsIntegral ℤ (D * PowerSeries.coeff k y)

namespace Sys
variable {R R' ι : Type*} [CommRing R] [CommRing R'] [Fintype ι] [DecidableEq ι] (S : Sys R ι)

def map (f : R →+* R') : Sys R' ι :=
  ⟨S.q.map f, S.A.map (Polynomial.map f), by simpa using S.unit.map f⟩

def Solves {κ : Type*} (Y : Matrix ι κ R⟦X⟧) : Prop :=
  (S.q : R⟦X⟧) • Y.map (PowerSeries.derivative (R := R)) = S.A.map (fun a : R[X] => (a : R⟦X⟧)) * Y

def fund [Algebra ℚ R] : Matrix ι ι R⟦X⟧ :=
  .of fun i j => .mk fun n => (n.factorial : ℚ)⁻¹ • (Ring.inverse (S.q.coeff 0) ^ n * (higher S.q S.A n i j).coeff 0)

def Arithmetic : Prop := ∀ k, IsAlgebraic ℤ (S.q.coeff k) ∧ ∀ i j, IsAlgebraic ℤ ((S.A i j).coeff k)

def Flat : Prop := S.Arithmetic ∧
  ∃ M : ℕ, 0 < M ∧ ∀ p : ℕ, p.Prime → ∀ i j k, ∃ c : R, IsIntegral ℤ c ∧ M ^ p * (higher S.q S.A p i j).coeff k = p * c

def IsG [Algebra ℚ R] : Prop := S.Arithmetic ∧ ∀ i j, SmallDenominators (S.fund i j)

def Irred [Algebra ℚ R] : Prop := ∀ h : Matrix ι ι R[X], ∑ i, ∑ j, (h i j : R⟦X⟧) * S.fund i j = 0 → h = 0

def _root_.PCurvatureTheory.Puiseux [Algebra ℚ R] (u : R[X]) (B : Matrix ι ι R[X]) : Prop :=
  ∃ (H : Matrix ι ι R⟦X⟧) (e : ι → ℚ), H.det ≠ 0 ∧
    (u : R⟦X⟧) • ((PowerSeries.X : R⟦X⟧) • H.map (PowerSeries.derivative (R := R)) + H * diagonal fun i => algebraMap ℚ R⟦X⟧ (e i)) =
      B.map (fun a : R[X] => (a : R⟦X⟧)) * H

def deg : ℕ := 1 + max S.q.natDegree (Finset.univ.sup fun ij : ι × ι => (S.A ij.1 ij.2).natDegree)

def Tame [Algebra ℚ R] : Prop :=
  S.q.Splits ∧ (∀ s, Puiseux (taylor s S.q) (S.A.map fun a => X * taylor s a)) ∧
    Puiseux (reflect S.deg S.q) (S.A.map fun a => -reflect S.deg (X * a))

def IsBetti (S : Sys ℂ ι) (E : Subfield ℂ) (B : ℂ → Matrix ι ι ℂ) : Prop :=
  (∀ z, IsUnit (B z)) ∧ ∀ (U : Set ℂ) (y : ℂ → ι → ℂ), IsOpen U → Convex ℝ U →
    (∀ z ∈ U, S.q.eval z ≠ 0 ∧ HasDerivAt y ((S.q.eval z)⁻¹ • S.A.map (eval z) *ᵥ y z) z) →
    ∀ a ∈ U, ∀ b ∈ U, (∀ i, ((B a)⁻¹ *ᵥ y a) i ∈ E) → ∀ i, ((B b)⁻¹ *ᵥ y b) i ∈ E

def AlgebraicMonodromy (S : Sys ℂ ι) : Prop := ∃ (E : Subfield ℂ) (B : _), FiniteDimensional ℚ E ∧ S.IsBetti E B

def Algebraic [Algebra ℚ R] : Prop := ∀ i j, IsAlgebraic R[X] (S.fund i j)

end Sys
end PCurvatureTheory
