import PCurvature.Statement.Curvature
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

namespace PCurvatureTheory
open Polynomial NumberField
open scoped PowerSeries

def Grothendieck : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X]) (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) → ∀ i, IsAlgebraic L[X] (y i)

end PCurvatureTheory
