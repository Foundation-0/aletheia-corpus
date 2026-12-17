/- Reading edition
Defines a quantifier wrapper over Lie lattices with bounded structure constants and
representation size, then uses it to state étale lift bounds and bounded generic lift
conditions.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.L.LocalizedEtaleLiftConditions

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LocalizedEtaleBounds
open PureShimura2 PureShimura2.BinaryPolynomial2

def UniformBoundedLatticeStatement (P : ∀ {n : ℕ} (_ : LieLattice2 n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : LieLattice2 n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), ScaleAtLeast65536 R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def BoundedValuationDuality (F : ℕ → ℕ) : Prop := UniformBoundedLatticeStatement fun L ι _ _ c₀ R => (periodPoints2 L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.SpannedByBounded → DualityCondition L O ((c.factorial * β) ^ c) U
def BoundedGenericLift2 (F : ℕ → ℕ) : Prop := UniformBoundedLatticeStatement fun L ι _ _ c₀ R => valuedInvariant (F R) (HasLocalRepresentationWitness c₀ L ι)

end PureShimuraBounds2.LocalizedEtaleBounds
