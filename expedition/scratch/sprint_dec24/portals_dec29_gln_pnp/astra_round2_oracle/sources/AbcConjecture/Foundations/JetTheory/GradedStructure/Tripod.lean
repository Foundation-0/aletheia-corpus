module

public import AbcConjecture.Foundations.JetTheory.RankTwo
public import AbcConjecture.Foundations.HarderNarasimhan.FiberContinuity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

open Classical in
structure Tripod (L : OnePoint K → FiberFiltration M) : Prop where
  opp : ∀ s s', s ≠ s' → Fil.Opp (L (rat p s)) (L (rat p s'))
  unstable₂ : ∀ s, hInf p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty} L (rat p s) = L (rat p s)
def KeptByThreeGradings (L : OnePoint K → FiberFiltration M) (y : FiberFiltration M) : Prop :=
  Fil.Keeps (L (0 : K)) (L (1 : K)) y ∧ Fil.Keeps (L (0 : K)) (L OnePoint.infty) y ∧
    Fil.Keeps (L (1 : K)) (L OnePoint.infty) y
def Atomless (L : OnePoint K → FiberFiltration M) : Prop := ∀ s a, (L (rat p s)).law {a} = 0
end AbcFoundations.JetTheory
