import PCurvature.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix
open scoped PowerSeries
variable {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]

structure Sys.Reduction (S : Sys K ι) (C p : ℕ) [Fact p.Prime] where
  f : K →+* ℚ_[p]
  Y : Matrix ι ι ℤ_[p]⟦X⟧
  coe_Y (n i j) : (PowerSeries.coeff n (Y i j) : ℤ_[p]) = f (PowerSeries.coeff n (S.fund i j))
  d : (ZMod p)[X]
  G : Matrix ι ι (ZMod p)[X]
  φ : Matrix ι ι (ZMod p)
  d_ne : d ≠ 0
  unit : IsUnit φ
  degree_d : d.natDegree ≤ C * p
  degree_G (i j) : (G i j).natDegree ≤ C * p
  eq : (d : (ZMod p)⟦X⟧) • (Y.map (PowerSeries.map PadicInt.toZMod) * φ.map (PowerSeries.C (R := ZMod p))) =
    G.map (fun a : (ZMod p)[X] => (a : (ZMod p)⟦X⟧)) * (Y.map (PowerSeries.map PadicInt.toZMod)).map (PowerSeries.expand p (NeZero.ne p))

namespace Sys.Reduction
variable {S : Sys K ι} {C p : ℕ} [Fact p.Prime] (R : S.Reduction C p)

def frobenius (n : ℕ) (α : AlgebraicClosure (ZMod p)) : Matrix ι ι (AlgebraicClosure (ZMod p)) :=
  ((List.range n).map fun i => (aeval (α ^ p ^ i) R.d)⁻¹ • R.G.map (aeval (α ^ p ^ i))).prod

def Torsion (m : ℕ) : Prop :=
  ∃ n₀ > 0, ∀ᶠ α in Filter.cofinite, ∀ n > 0, n₀ ∣ n → α ^ p ^ n = α → ∀ z, (R.frobenius n α).charpoly.IsRoot z → z ^ m = 1

end Sys.Reduction
end PCurvatureTheory
