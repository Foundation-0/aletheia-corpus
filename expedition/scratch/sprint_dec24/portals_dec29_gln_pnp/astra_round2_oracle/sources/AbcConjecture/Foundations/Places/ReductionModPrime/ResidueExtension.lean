module

public import AbcConjecture.Foundations.Places.Reduction.Defs
import AbcConjecture.Foundations.Places.ReductionModPrime.Transport

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

private theorem castMatrix_map {ι κ : Type} (t : Matrix κ ι ℤ) : (intCastMatrix₂ K t).map (algebraMap K K') = intCastMatrix₂ K' t := by
  ext k i
  simp

namespace FiniteLengthSystem.BaseChange
variable {M : FiniteLengthSystem.{0} K} {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange M N) {ι : Type} [Fintype ι]

private def ord (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι := ⟨B.app ι, OrderHomClass.mono _⟩

private theorem rel_app (S S' : M.Sub ι) : N.rel (B.app ι S) (B.app ι S') = M.rel S S' := by
  simp only [rel_eq_ofReal, ValLat.rel, val_eq_length, ← InfHomClass.map_inf, B.length_app]
end FiniteLengthSystem.BaseChange

variable [Algebra.IsAlgebraic K K']

private theorem LeveledPartitionPartyModel.carrier_baseChange (A : LeveledPartitionPartyModel K) {N : FiniteLengthSystem.{0} K'} (B : FiniteLengthSystem.BaseChange A.M N)
    {b : FiniteLengthSystem.Act (GG Name) N}
    (hb : ∀ g S, (b.hom g).app Unit (B.app Unit S) = B.app Unit ((A.act.hom g).app Unit S)) :
    A.Carrier N (B.ord Unit) b where
  lg := B.length_app Unit
  top := (B.app Unit).map_top'
  act := hb
  pair _ _ _ _ _ _ := (congrArg val ((B.app Unit).map_inf' _ _).symm).trans (B.length_app Unit _)
  power c _ κ _ _ v x a hx :=
    B.congr (fun i : κ => (A.F (c.pow (x i))).step (a i))
      (fun i => (A.F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i))
      (fun t j => A.power c t (fun i => x (j i)) (fun i => a (j i)) fun i => hx (j i)) v id

theorem Reduction.exists_extend {A : LeveledPartitionPartyModel ℚ} {T : Closed} {b : Bars A.M T} (r : Reduction A b K) :
    Nonempty (Reduction A b K') := by
  obtain ⟨N, ⟨B⟩⟩ := r.res.M.exists_baseChange' (K' := K')
  obtain ⟨a, ha⟩ := B.exists_act ⟨r.res.act, r.res.act_length⟩
  refine ⟨{ res := (r.res.carrier_baseChange B fun g => ha g Unit).model
            red := (B.ord _).comp r.red
            reduction_length S := (B.length_app _ _).trans (r.reduction_length S)
            red_F x c hx := congrArg (B.app Unit) (r.red_F x c hx)
            red_act g ι _ S := (congrArg (B.app ι) (r.red_act g ι S)).trans (ha g ι _).symm
            red_oplus S S' := (congrArg (B.app _) (r.red_oplus S S')).trans (B.app_oplus _ _)
            red_map t S := ?_ }⟩
  obtain ⟨le, rel⟩ := r.red_map t S
  have e := B.app_map (intCastMatrix₂ K t) (r.red S)
  rw [castMatrix_map] at e
  exact ⟨e.symm.trans_le (OrderHomClass.mono (B.app _) le),
    (congrArg (N.rel _) e.symm).trans_le ((B.rel_app _ _).trans_le rel)⟩

end AbcFoundations
