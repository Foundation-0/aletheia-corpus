import Foundations.RangeCriterion
import Foundations.Extendible

/-! Preservation under forcing of rank below the cardinal, in the
setting of the Berkeley argument. The high rank targets come from
the unbounded supercompacts of the original ground. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Order Forcing Iteration Preserve
variable {M P R g : Z} {δ : Ord}

theorem supercompact_preserved (b : Base M P R) (gen : Generic M P R g)
    (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (small : max P.rank R.rank < δ) : SupercompactIn (extension M g) δ := by
  have m := b.model
  have hd := sc.2.1.1
  apply sufficient (b.zf gen) (b.ground gen hd) sc.1
  intro β lt a ha
  obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp ha
  obtain ⟨η,ed,α,ae,lower,ζ,dz,hζ,v,w,j,hj,e,fix,mov,u,hu,k⟩ :=
    ranks m sc unb (max_lt lt small) ht
  obtain ⟨ba,l⟩ := max_lt_iff.mp lower
  obtain ⟨pa,ra⟩ := max_lt_iff.mp l
  have hη := m.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr ed)
  have p := b.order.conditions
  have r := b.order.order
  have az := ae.trans (ed.trans dz)
  have pv := rankIn_iff.mpr ⟨p,pa.trans ae⟩
  have rv := rankIn_iff.mpr ⟨r,ra.trans ae⟩
  have pw := rankIn_iff.mpr ⟨p,pa.trans az⟩
  have rw' := rankIn_iff.mpr ⟨r,ra.trans az⟩
  obtain ⟨c,left⟩ := Preserve.restrict b gen v low pv rv
  obtain ⟨d,right⟩ := Preserve.restrict b gen w low pw rw'
  have fixed := fixes v w e ae fix
  have s : SameOrder (rankIn M η) (rankIn M ζ) P R g j :=
    ⟨c,d,left,right,e,fixed _ p pa,fixed _ r ra,
      fun _ h => fixed _ (b.point h) ((rank_lt_of_mem h).trans pa)⟩
  obtain ⟨f,hf,lift,com,ord⟩ := lift_internal b gen hη hζ s hj
  have ax := Preserve.ranked (m.trans _ hη (Ordinal.toZFSet_mem_toZFSet_iff.mpr ae)) ae
  have us : val g u ∈ rankIn (extension M g) η :=
    rankIn_iff.mpr ⟨(eval_extension _ _ _).mpr ⟨_,low hu,rfl⟩,
      (val_rank _ _).trans_lt (rankIn_iff.mp hu).2⟩
  exact ⟨η,ed,α,ae,ba,ζ,dz,cut_zf b gen v pv rv,cut_zf b gen w pw rw',f,hf,lift,
    fun ξ l => (ord _ (v.trans _ ax (Ordinal.toZFSet_mem_toZFSet_iff.mpr l))).trans (fix _ l),
    (ord _ ax).trans mov,_,us,(com _ hu).trans (congrArg (val g) k)⟩

theorem supercompact_after_small (b : Base M P R) (gen : Generic M P R g)
    (unb : UnboundedExtendibles M) (large : ExtendibleIn M δ)
    (small : max P.rank R.rank < δ) : SupercompactIn (extension M g) δ :=
  supercompact_preserved b gen (unbounded_supercompacts b.model unb)
    (supercompact_of_extendible b.model large) small

theorem unbounded_preserved (b : Base M P R) (gen : Generic M P R g)
    (unb : UnboundedSupercompacts M) : UnboundedSupercompacts (extension M g) := by
  intro α ha
  obtain ⟨t,ht,eq⟩ := (eval_extension _ _ _).mp ha
  have le := val_rank g t
  rw [eq,Ordinal.rank_toZFSet] at le
  let A := insert t ({P,R} : Z)
  have hA : A ∈ M := b.model.adjoin ht (b.model.pair _ b.order.conditions _ b.order.order)
  obtain ⟨δ,l,k⟩ := unb _ (b.model.rankOrdinal hA)
  have small {x : Z} (h : x ∈ A) := (rank_lt_of_mem h).trans l
  exact ⟨δ,le.trans_lt (small (mem_insert _ _)),supercompact_preserved b gen unb k
    (max_lt (small (by simp [A])) (small (by simp [A])))⟩

end
end UniversalDet.Foundations
