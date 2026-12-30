import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basic

namespace PCurvatureTheory
open Polynomial
variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

noncomputable def higher (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 => q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n + higher q A n * A

def ZeroCurvature (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

end PCurvatureTheory
