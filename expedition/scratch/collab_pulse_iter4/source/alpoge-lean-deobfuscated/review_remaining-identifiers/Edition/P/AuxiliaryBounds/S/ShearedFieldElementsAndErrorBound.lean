/- Reading edition
Defines field elements obtained from row shears of digit coordinates, node values extended
by zero at infinity, and an explicit polynomial error bound involving a conditional
entropy term.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)

def shearedFieldElement (n : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → SampleDomain → ZMod (p ^ n)) (i j : σ) (s : ℤ) : W.M.F :=
  Cone.coneSum2 S n b fun ω α => rowShear2 E i j (s : ZMod (p ^ n)) α ω

def extendByZeroAtInfinity2 (x : ℤ → W.M.F) (r : OnePoint (ZMod p)) : W.M.F := r.elim 0 fun v => x (v.val : ℤ)

def shearErrorBound (scale12 T τ : ℝ) (card k : ℕ) : ℝ :=
  10 ^ 4 * scale12 ^ 2 * T ^ 4 * (1 + k ^ 2 * entropyScale (8 * card * τ) (3 * T ^ 2))

end ZeroEstimates
