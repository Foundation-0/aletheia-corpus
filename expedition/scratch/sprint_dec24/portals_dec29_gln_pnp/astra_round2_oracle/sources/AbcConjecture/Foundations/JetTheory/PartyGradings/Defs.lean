module

public import AbcConjecture.Foundations.JetTheory.Projections

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

class LeveledPartitionPartyModel.IsDense {K : Type} [Field K] (W : LeveledPartitionPartyModel K) : Prop where
  dense : ∀ (ι : Type) [Fintype ι], W.M.WordClosure W.steps ι = Set.univ
  big : ∃ α : K, α ≠ 0 ∧ α ≠ 1

namespace JetTheory
variable {K : Type} [Field K] (W : LeveledPartitionPartyModel K) {Γ Δ : Type}

theorem smulComm : ∀ (g : Ren) (c : ℝ≥0) (y : W.M.F), g • c • y = c • g • y := W.mv_smul
instance : SMulCommClass Ren ℝ≥0 W.M.F := ⟨smulComm W⟩

def FZ (Z : NameSampleSpace → Γ) : W.M.F := W.F (LeveledPartitionParty.F (Setoid.ker Z))
def negCoordinateFiltration (I : Finset Name) : W.M.F := W.F (LeveledPartitionParty.FT ⊤ I)
def Blk.top (B : Blk) : W.M.F := W.F (LeveledPartitionParty.F B.var)
def Blk.neg (B : Blk) : W.M.F := B.g • negCoordinateFiltration W B.I
def HasWordLimitSteps (y : W.M.F) : Prop := ∀ t, y.step t ∈ W.M.WordClosure W.steps Unit
def stepsOff (I : Finset Name) : Set (W.M.Sub Unit) := {U | ∃ I', Disjoint I I' ∧ U ∈ stepsOn LeveledPartitionParty.Plus W.F I'}
def SubOff (I : Finset Name) {ι : Type} [Fintype ι] (S : W.M.Sub ι) : Prop := S ∈ W.M.WordClosure (stepsOff W I) ι
def LivesOff (I : Finset Name) (y : W.M.F) : Prop := ∀ t, SubOff W I (y.step t)
def Blk.Off (B : Blk) (y : W.M.F) : Prop := LivesOff W B.I (B.g⁻¹ • y)
def HasSubGaussianMoments {L : Type} [RkLat L] (x : Fil L) : Prop := ∀ k : ℕ, Integrable (fun t : ℝ => t ^ (2 * k)) x.law ∧
  ∫ t, t ^ (2 * k) ∂x.law ≤ (Nat.doubleFactorial (2 * k - 1) : ℝ) * nrm x ^ (2 * k)

end JetTheory
end AbcFoundations
