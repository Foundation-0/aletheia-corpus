import PCurvature.ZeroEstimate.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace PCurvatureTheory.Zero
open Polynomial Module
open scoped PowerSeries
variable {κ R ι : Type*} [Field κ] [CommRing R] [Algebra κ R] [Fintype ι] [DecidableEq ι]

def termwise {R' : Type*} (f : R → R') (y : R⟦X⟧) : R'⟦X⟧ := .mk fun n => f (PowerSeries.coeff n y)

def Independent (Z : Matrix ι ι κ⟦X⟧) (D W : ℕ) : Prop :=
  ∀ h : Matrix ι ι κ[X], (∀ a b, (h a b).natDegree ≤ D) → PowerSeries.X ^ W ∣ ∑ a, ∑ b, (h a b : κ⟦X⟧) * Z a b → h = 0

def Moves (Z Z' : Matrix ι ι κ⟦X⟧) (D W : ℕ) : Prop :=
  ∀ (g : κ[X]) (f : Matrix ι ι κ[X]) (c : Matrix ι ι κ), g.natDegree ≤ D → (∀ a b, (f a b).natDegree ≤ D) →
    (∀ a b, PowerSeries.X ^ W ∣ (g : κ⟦X⟧) * (Z' - Z * c.map (PowerSeries.C (R := κ))) a b - (f.map (fun a : κ[X] => (a : κ⟦X⟧)) * Z) a b) → g = 0

variable (κ) in
def jetRank (n u : ℕ) (Z : Matrix ι ι R⟦X⟧) : ℕ :=
  (Set.range fun (β : Fin n → Fin u) (a b : Fin n → ι) => ∏ i, PowerSeries.coeff (β i) (Z (a i) (b i))).finrank κ

variable (κ R ι) in
structure Frame (C : ℕ) where
  point : R →ₐ[κ] κ
  Z : Matrix ι ι R⟦X⟧
  q : κ[X]
  Δ : R[X]
  Z_zero : Z.map (PowerSeries.constantCoeff (R := R)) = 1
  q_zero : q.coeff 0 = 1
  Δ_zero : Δ.coeff 0 = 1
  q_le : q.natDegree ≤ C
  Δ_le : Δ.natDegree ≤ C

namespace Frame
variable {C : ℕ} (V : Frame κ R ι C)

def Solves (i : ℕ) (I : Ideal R⟦X⟧) : Prop :=
  ∃ A : Matrix ι ι R[X], ∀ a b, (A a b).natDegree ≤ C * (i + 1) ∧
    V.Δ * (fun y => (V.q.map (algebraMap κ R) : R⟦X⟧) * PowerSeries.derivative y)^[i] (V.Z a b) - (A.map (fun a : R[X] => (a : R⟦X⟧)) * V.Z) a b ∈ I

def Good (D W : ℕ) : Prop :=
  Independent (V.Z.map (termwise V.point)) D W ∧
    ∀ t : R →ₗ[κ] κ, t ≠ 0 → (∀ x y, t (x * y) = V.point x * t y + t x * V.point y) → Moves (V.Z.map (termwise V.point)) (V.Z.map (termwise t)) D W

def Thick (d k : ℕ) : Prop := k ^ d ≤ d ^ d * finrank κ (R ⧸ RingHom.ker V.point ^ k)

end Frame

def nabla (q : R[X]) (A h : Matrix ι ι R[X]) : Matrix ι ι R[X] := q • h.map derivative + h * A

def wronskian (q : R[X]) (A : Matrix ι ι R[X]) {N : ℕ} (o : Fin N × ι × ι → ℕ) : R :=
  (Matrix.of fun b b' : Fin N × ι × ι => ((nabla q A)^[o b] (.single b'.2.1 b'.2.2 (X ^ (b'.1 : ℕ)))).trace.coeff 0).det

def wronskians (q : R[X]) (A : Matrix ι ι R[X]) (N W : ℕ) : Set R :=
  Set.range fun o : Fin N × ι × ι → Fin W => wronskian q A (o ·)

def Equation (q : κ[X]) (A G : Matrix ι ι R[X]) (n : ℕ) : Prop :=
  ∃ (m : ℕ) (D : (Fin n → Fin m) → MvPolynomial (Fin n) κ), D ≠ 0 ∧ ∀ a b : Fin n → ι,
    ∑ β, (D β).map (algebraMap κ R) * ∏ i, aeval (MvPolynomial.X i : MvPolynomial (Fin n) R) ((nabla (q.map (algebraMap κ R)) A)^[β i] G (a i) (b i)) = 0

def Integral (O : Set R) (q : R[X]) (A : Matrix ι ι R[X]) : Prop :=
  ∃ (m : ℕ) (c : Fin m → R[X]), (∀ i k, (c i).coeff k ∈ O) ∧ (nabla q A)^[m] 1 = ∑ i, c i • (nabla q A)^[i] 1

end PCurvatureTheory.Zero
