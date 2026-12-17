/- Reading edition
Packages the hypotheses on parameters b, C, c0, J and t used in a large-parameter regime,
with prime-indexed local data, a filter of instances with t large, and a coefficient size
class.
-/

import P.CoordinateModels.S.ScaleMomentFrameApproximation

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly

structure LargeParameterBounds (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  hLogLe46 : Real.log J ≤ t
  powerBound3 : 20 ≤ J
  twentyLeB : 20 ≤ b
  t_lower_bound : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  t_pow_c_le : t ^ C ≤ J
  powLeJ : t ^ (10 * (b + 30)) ≤ J

structure Setup2 {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.DegreeEstimates c₀
  special_linear : LargeParameterBounds n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) n
  hScheme2 : ScaleHypotheses d b C J (geometricGrid (1 / 2) (etaOfScale J) (Real.log J ^ b)) ζ
  frameApproximation : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    CoordinateModels.FrameApproximation.FrameApproximationData (etaOfScale J) (geometricGrid (1 / 2) (etaOfScale J) (Real.log J ^ b)) (ceilLogPow b J)
        (ζ' P) (ζ P)

namespace Setup2
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ}
def t (W : Setup2 d n) : ℝ := Real.log W.J
def Λ (W : Setup2 d n) : Finset ℝ := geometricGrid (1 / 2) (etaOfScale W.J) (Real.log W.J ^ W.b)
end Setup2

def largeParameterThreshold : ℝ := 10 ^ 30
def largeTFilter {A : ArithmeticModel} (d : DegreeTheory A) (n : ℕ) : Filter (Setup2 d n) := Filter.principal {W | largeParameterThreshold ≤ W.t}

class Control (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end ArithmeticCore.E
