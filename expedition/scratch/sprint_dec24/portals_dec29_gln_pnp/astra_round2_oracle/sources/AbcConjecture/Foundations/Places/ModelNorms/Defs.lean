module

public import AbcConjecture.Foundations.Places.AlphabetModels
public import AbcConjecture.Foundations.Places.Tags
public import AbcConjecture.Foundations.Places.Residue

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

variable {N : Type} [Alphabet N] [DecidableEq N]

structure VolumeRealization (Q : LeveledPartitionParty N → Prop) (f : SysFun N) where
  T : Closed
  U : LeveledPartitionParty N → T.Sub Unit
  U_zero : U LeveledPartitionParty.zero = T.o
  mem : ∀ x, Q x → U x ∈ T.C Unit
  gen : T.toNormSys.Gen fun p : {x // Q x} × ℝ => T.pw p.2 (U p.1.1)
  value : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q →
    T.toNormSys.vol (PP.Sub.span s.v fun i => T.pw (-s.β i) (U (s.x i))) = f s

structure Under (Q : LeveledPartitionParty N → Prop) (J f : SysFun N) : Prop where
  laws : Laws Q f
  le : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Sys N ρ κ), s.Valid Q → f s ≤ J s

variable {Q : LeveledPartitionParty N → Prop} {J f : SysFun N} {Δ : ℕ → SysFun N}
theorem IsModel.under (h : IsModel Q J Δ) : Under Q J J := ⟨h.laws, fun _ _ => le_rfl⟩
theorem IsModel.under_prime (h : IsModel Q J Δ) {ℓ : ℕ} (hℓ : ℓ.Prime) : Under Q J (Δ ℓ) :=
  ⟨h.towers.laws ℓ hℓ, h.towers.le ℓ hℓ⟩

def PairLaw (Q : LeveledPartitionParty N → Prop) (f : SysFun N) : Prop :=
  ∀ (I : Finset N) (x x' : LeveledPartitionParty N) (ϑ : ℝ), Q x → Q x' → LeveledPartitionParty.OneChain I x x' →
    f (Sys.pair x x' ϑ) = ϑ + normalExcess (LeveledPartitionParty.entropyDist I x x') ϑ

namespace VolumeRealization
variable (R : VolumeRealization Q f)
def rayAt (x : LeveledPartitionParty N) (β t : ℝ) : R.T.Sub Unit :=
  R.T.o ⊓ R.T.pw (Real.exp t * β) (R.U (x.scale (Real.exp t)))
def ray (x : LeveledPartitionParty N) (β : ℝ) : R.T.Sub Unit := R.T.closedInf (Set.range (R.rayAt x β))
def raySpanAtHeight {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : Sys N ρ κ) (b : ℝ) : R.T.Sub ρ :=
  PP.Sub.span s.v fun i => R.ray (s.x i) (b - s.β i)

end VolumeRealization

end AbcFoundations
