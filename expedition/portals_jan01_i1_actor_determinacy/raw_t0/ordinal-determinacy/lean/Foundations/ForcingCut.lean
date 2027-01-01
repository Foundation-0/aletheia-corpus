import Foundations.SupercompactCut
import UniversalDet.IterationLift
import UniversalDet.LimitDown

/-! Set forcing commutes with any ground rank cut which itself
satisfies ZF and contains the order. No external regularity is used. -/
namespace UniversalDet.Foundations.Preserve
noncomputable section
open ZFSet Order Forcing Iteration
variable {M D P R g : Z} {η : Ord}

theorem low : rankIn M η ⊆ M := fun _ h => (rankIn_iff.mp h).1

theorem restrict (b : Base M P R) (gen : Generic M P R g)
    (d : ModelsZF D) (sub : D ⊆ M) (hp : P ∈ D) (hr : R ∈ D) :
    Base D P R ∧ Generic D P R g :=
  ⟨⟨d,hp,hr,b.order.domain,b.order.refl,b.order.trans⟩,
    gen.nonempty,gen.cond,gen.upward,gen.directed,fun _ h => gen.meet _ (sub h)⟩

theorem ext_cut (b : Base M P R) (gen : Generic M P R g)
    (d : ModelsZF (rankIn M η)) (hp : P ∈ rankIn M η) (hr : R ∈ rankIn M η) :
    extension (rankIn M η) g = rankIn (extension M g) η := by
  obtain ⟨c,small⟩ := restrict b gen d low hp hr
  have w := c.zf small
  ext x
  constructor
  · intro h
    obtain ⟨t,ht,rfl⟩ := (eval_extension _ _ _).mp h
    exact rankIn_iff.mpr ⟨(eval_extension _ _ _).mpr ⟨_,low ht,rfl⟩,
      (val_rank _ _).trans_lt (rankIn_iff.mp ht).2⟩
  intro h
  induction x using WellFounded.induction
      (show WellFounded (fun a b : Z => a.rank < b.rank) from
        InvImage.wf ZFSet.rank (inferInstance : WellFoundedLT Ord)) with
  | h x ih =>
    obtain ⟨xe,xr⟩ := rankIn_iff.mp h
    have ord : x.rank.toZFSet ∈ rankIn M η := by
      obtain ⟨t,ht,e⟩ := (eval_extension _ _ _).mp xe
      have le := val_rank g t
      rw [e] at le
      refine rankIn_iff.mpr ⟨?_,by rwa [Ordinal.rank_toZFSet]⟩
      rcases le.eq_or_lt with l|l
      · rw [l]; exact b.model.rankOrdinal ht
      exact b.model.trans _ (b.model.rankOrdinal ht) (Ordinal.toZFSet_mem_toZFSet_iff.mpr l)
    have level := w.rank_mem (c.ground small ord)
    obtain ⟨t,ht,e⟩ := (eval_extension _ _ _).mp level
    have sub : x ⊆ val g t := by
      rw [e]
      intro y hy
      have l := rank_lt_of_mem hy
      exact rankIn_iff.mpr ⟨ih y l (rankIn_iff.mpr ⟨(b.zf gen).trans _ xe hy,l.trans xr⟩),l⟩
    obtain ⟨a,ha,le,k⟩ := b.shrink gen (low ht) xe sub
    have pr := d.product (coords_mem d ht) hp
    exact (eval_extension _ _ _).mpr ⟨a,rankIn_iff.mpr
      ⟨ha,(rank_mono le).trans_lt (rankIn_iff.mp pr).2⟩,k⟩

theorem cut_zf (b : Base M P R) (gen : Generic M P R g)
    (d : ModelsZF (rankIn M η)) (hp : P ∈ rankIn M η) (hr : R ∈ rankIn M η) :
    ModelsZF (rankIn (extension M g) η) := by
  obtain ⟨c,small⟩ := restrict b gen d low hp hr
  rw [← ext_cut b gen d hp hr]
  exact c.zf small

end
end UniversalDet.Foundations.Preserve
