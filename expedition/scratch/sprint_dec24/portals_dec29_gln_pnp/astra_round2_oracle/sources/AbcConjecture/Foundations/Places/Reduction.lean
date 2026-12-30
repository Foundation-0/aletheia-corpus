module

public import AbcConjecture.Foundations.Places.Reduction.Defs
import AbcConjecture.Foundations.Places.ReductionModPrime.PrimeField
import AbcConjecture.Foundations.Places.ReductionModPrime.ResidueExtension

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem Full.Local.exists_reduction {Z : Full} (P : Nat.Primes) (D : Z.Local P) :
    Nonempty (Reduction Z.partitionPartyModelAtZero D.bars (Kbar P)) :=
  haveI : Fact P.1.Prime := ⟨P.2⟩
  D.exists_reduction_zmod.elim fun r => r.exists_extend (K' := AlgebraicClosure (ZMod P.1))

end AbcFoundations
