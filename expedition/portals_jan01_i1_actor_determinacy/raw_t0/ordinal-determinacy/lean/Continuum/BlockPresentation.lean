import Continuum.BlockDecode
import UniversalDet.StageSupport

/- Adapted from UniversalDet.StagePresentation for mixed row types. -/
namespace CanonicalContinuum.Flat.Block.Layer
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Forcing UniversalDet.Search.Code ZFSet
open UniversalDet.Stages (Series Data Table Background Fits Cut Tidy Over over_iff Limits
  limits_code limits_iff line in_line line_mem Fiber fiber_iff tidy_code tidy_take line_take
  twice terms entries entries_mem take_sub joinAt join_low join_high join_take)
local notation "Ord" => UniversalDet.Ord
variable {M H P R G : Z} {S : Series} {i j k : Ord}
    {d : Layer M S i H P R} {v : d.Labels} {a b : d.Point}

theorem Point.realOrder (a b : d.Point) (le : k ≤ i) :
    a ≤ d.frame.proj k b ↔ d.frame.extendsTo k (d.decode a.code) (d.decode b.code) := by
  change a ≤ d.stem k (d.decode b.code) ↔ _
  rw [Point.le_proj _ _ le]
  constructor
  · rintro r j hj _ ⟨G,g,rfl⟩ h
    have l := hj.trans_le le
    change (d.stem j (d.decode a.code)).code ∈ G at h
    rw [a.project l.le] at h
    rw [a.read.eval_eq le_rfl l g,b.read.eval_eq le_rfl l g]
    exact r j hj _ (d.projected g l) (mem_inter.mpr ⟨h,d.projects a.cond l⟩)
  · intro r j hj F gen hf
    have l := hj.trans_le le
    obtain ⟨G,g,hg,e⟩ := d.continue_from l gen hf
    have h : d.stem j (d.decode a.code) ∈ d.visible G := by
      change (d.stem j (d.decode a.code)).code ∈ G
      rwa [a.project l.le]
    have t := r j hj (d.visible G) ⟨G,g,rfl⟩ h
    rw [a.read.eval_eq le_rfl l g,b.read.eval_eq le_rfl l g,e] at t
    exact t

theorem filter (d : Layer M S i H P R) (gen : Generic M P R G) :
    FilterOn (d.visible G) := by
  constructor
  · intro a b ha h
    exact gen.upward a.code ha b.code b.mem h
  · intro a b ha hb
    obtain ⟨x,hx,u,w⟩ := gen.directed a.code ha b.code hb
    exact ⟨⟨x,gen.cond _ hx⟩,hx,u,w⟩

theorem presentation (d : Layer M S i H P R) : d.frame.Presentation := by
  constructor
  · rintro _ ⟨G,g,rfl⟩
    exact d.filter g
  · intro a
    obtain ⟨G,g,hg⟩ := d.base.through d.count a.mem
    exact ⟨d.visible G,⟨G,g,rfl⟩,hg⟩
  · intro a j hj
    exact a.normal hj
  · rintro k v hi ⟨p,r⟩ j hj a ⟨x,y⟩ h
    exact r.typed hi hj h
  · rintro k v hi ⟨p,r⟩ j hj _ ⟨G,g,rfl⟩ h
    exact r.decide hi hj g h
  · exact fun a => a.legal
  · exact fun _ _ h => stem_congr h
  · exact fun a => a.output.stem_eq le_rfl
  · rintro k v hi ⟨p,r⟩ _ j hj
    exact r.decode hi hj
  · intro j k v le hi n _
    change d.Native k v at n
    exact Point.inj (((d.stem k v).project (le.trans hi)).trans ((n.output hi).initial le hi).symm)
  · intro k hi a
    exact (a.le_proj a hi).mpr reflexive
  · intro j k le hi a b h
    exact Point.mono le hi h
  · exact fun hi a b => a.realOrder b hi
  · intro k hi a
    exact ⟨_,a.read.take hi le_rfl⟩

theorem tail (a : d.Point) (le : j ≤ k) (hi : k < i) : d.frame.read (d.frame.proj j a) k = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ⟨b,x,y⟩ h
  change Row.triple b.code x y ∈ line k.toZFSet (d.stem j (d.decode a.code)).code at h
  rw [a.project (le.trans hi.le),tidy_take.missing le] at h
  exact notMem_empty _ h

end
end CanonicalContinuum.Flat.Block.Layer
