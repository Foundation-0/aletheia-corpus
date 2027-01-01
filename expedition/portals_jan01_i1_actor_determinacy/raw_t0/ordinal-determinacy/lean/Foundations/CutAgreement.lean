import Foundations.BoardAgreement

/-! Compare the actual section parameters and the hierarchy in a
rank cut to their values in the ambient universe. -/
namespace UniversalDet.Foundations.Agreement
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {D M V X Y S A : Z} {δ θ α : Ord}
open Berkeley Preserve

theorem canonical (h : TowerTheorem) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (d : ModelsZFC (rankIn M θ))
    (small : UnboundedSupercompacts (rankIn M θ)) (outer : SupercompactIn M δ) (dt : δ < θ) (hs : OrdSet (rankIn M θ) S) :
    GHCode.Canonical (rankIn M θ) S ↔ GHCode.Canonical M S := by
  let D := rankIn M θ
  have cd : (D : Set Z).Countable := cnt.mono (fun _ k => low k)
  have r := CardinalCode.below m.1 unb outer d.1 dt
  have b := h M m cnt unb
  have a := h D d cd small
  let α := S.rank
  have ha := d.1.rankOrdinal hs.1
  let Y := (α+1).toZFSet
  have hy : Y ∈ D := by unfold Y; rw [Ordinal.toZFSet_add_one]; exact d.1.adjoin ha ha
  have ne : Y.Nonempty := ⟨α.toZFSet,Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_succ _)⟩
  have sub : S ⊆ Y := by
    intro x k
    have u := Ordinal.toZFSet_mem_toZFSet_iff.mpr ((rank_lt_of_mem k).trans (lt_succ _))
    rwa [(hs.2 _ k).toZFSet_rank_eq] at u
  have o : Y.IsOrdinal := isOrdinal_toZFSet _
  obtain ⟨s,ks⟩ := a δ r
  obtain ⟨u,ku⟩ := b δ outer
  have lim := r.2.1.limit d.1 r.1.le
  let p := GHCode.board s d cd lim hy o ne
  let q : Board D Y δ M := ⟨d.1,m,cnt,low,old d.1 closed,lim,hy,o,ne,u⟩
  have one : Full p := full p r.2.1.1 ks.1.reps (fun _ k _ => k)
  have two : Full q := full q (low r.2.1.1) ku.1.reps
    (fun _ k l => rankIn_iff.mpr ⟨k,l.trans dt⟩)
  exact (Cross.canonical_iff d cd small a.hereditary r s ks.1.reps hs).trans
    ((fixed p q closed one two (ks.2.1 Y hy o) (ku.2.1 Y (low hy) o) hs sub).trans
      (Cross.canonical_iff m cnt unb b.hereditary outer u ku.1.reps ⟨low hs.1,hs.2⟩).symm)

structure Correct (D M : Z) : Prop where
  small : ModelsZF D
  ambient : ModelsZF M
  sub : D ⊆ M
  full : ClosedUnderSubsets D M
  agrees : ∀ S, OrdSet D S → (GHCode.Canonical D S ↔ GHCode.Canonical M S)

theorem cut (h : TowerTheorem) (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (d : ModelsZFC (rankIn M θ))
    (small : UnboundedSupercompacts (rankIn M θ)) (outer : SupercompactIn M δ) (dt : δ < θ) :
    Correct (rankIn M θ) M :=
  ⟨d.1,m.1,low,closed,fun _ => canonical h m cnt unb d small outer dt⟩

namespace Correct
variable (c : Correct D M) {η : Ord}
include c

theorem alphabet (he : η.toZFSet ∈ D) : sets D η.toZFSet = sets M η.toZFSet := by
  ext S
  rw [mem_sets,mem_sets]
  constructor
  · rintro ⟨⟨s,k⟩,h⟩
    exact ⟨⟨s,c.sub k⟩,(c.agrees S ⟨k,fun _ t => (isOrdinal_toZFSet _).mem (s t)⟩).mp h⟩
  rintro ⟨⟨s,k⟩,h⟩
  have w := c.full _ he _ k s
  exact ⟨⟨s,w⟩,(c.agrees S ⟨w,fun _ t => (isOrdinal_toZFSet _).mem (s t)⟩).mpr h⟩

theorem clubs (he : η.toZFSet ∈ D) :
    Berkeley.filter D η.toZFSet = Berkeley.filter M η.toZFSet := by
  have hx := sets_in c.small he
  ext A
  rw [mem_filter,mem_filter,← c.alphabet he,same_countable c.small c.sub (old c.small c.full) hx,
    club_iff c.small c.sub c.full hx]
  exact ⟨fun h => ⟨⟨h.1.1,c.sub h.1.2⟩,h.2⟩,fun h =>
    ⟨⟨h.1.1,c.full _ (countable_in c.small hx) _ h.1.2 h.1.1⟩,h.2⟩⟩

theorem stage (he : η.toZFSet ∈ D) (α : Ord) :
    level D η.toZFSet α = level M η.toZFSet α := by
  unfold level
  rw [c.alphabet he,c.clubs he]

theorem inner : (N D).carrier ⊆ (N M).carrier := by
  intro x h
  obtain ⟨η,he,α,ha,k⟩ := (mem_iff c.small).mp h
  exact (mem_iff c.ambient).mpr ⟨_,c.sub he,_,c.sub ha,(c.stage he α) ▸ k⟩

theorem between {V : Z} (d : Correct V M) (sub : D ⊆ V) :
    Correct D V := ⟨c.small,d.small,sub,fun _ hx _ h => c.full _ hx _ (d.sub h),
      fun _ k => (c.agrees _ k).trans (d.agrees _ ⟨sub k.1,k.2⟩).symm⟩

end Correct
end
end UniversalDet.Foundations.Agreement
