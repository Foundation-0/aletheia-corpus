module

public import AbcConjecture.Foundations.Places.LocalData
public import AbcConjecture.Foundations.Places.ArithmeticData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

structure Reduction (A : LeveledPartitionPartyModel ℚ) {T : Closed} (b : Bars A.M T) (K : Type) [Field K] where
  res : LeveledPartitionPartyModel K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  reduction_length : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), FiniteLengthSystem.lg (M := res.M) (red S) = FiniteLengthSystem.lg S
  red_F : ∀ (x : LeveledPartitionParty Name) a, x.Plus → red ((A.F x).step a) = (res.F x).step a
  red_act : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  red_oplus : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.oplus S' : A.M.Sub (ι ⊕ κ)) = (red S).oplus (red S')
  red_map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (intCastMatrix₂ _ t) ≤ red (S.map (intCastMatrix₂ ℚ t)) ∧
    res.M.rel (red (S.map (intCastMatrix₂ ℚ t))) ((red S).map (intCastMatrix₂ _ t)) ≤
      T.rel (b.bar (S.map (intCastMatrix₂ ℚ t))) ((b.bar S).map t)

end AbcFoundations
