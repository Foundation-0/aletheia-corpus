module

public import AbcConjecture.Foundations.JetTheory.Bands.GradedFiberProperties
public import AbcConjecture.Foundations.JetTheory.Bands.MixedCells

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M}
open Member
def lineAt (v : Vec p) : OnePoint (ZMod p) → Vec p
  | OnePoint.infty => upV shE v
  | (s : ZMod p) => e p 0 + s • upV shE v
open Classical in
def cAll (z : OnePoint (ZMod p) → M.F) : StrongCurve₂ p M :=
  hC p (Finset.univ.map (rat p)) fun v => z (Function.invFun (rat p) v)
def Member.finiteLevelFiber (X : Member a) (j : ℕ) (θ : ℝ) (ϱ : ℕ) (v : Vec p) : M.F :=
  (cAll fun s => X.F (lineAt v s)).curveFiltrationGradedFiber j (0 : K) (cell₃ p X.opp j θ ϱ)

end AbcFoundations.JetTheory
