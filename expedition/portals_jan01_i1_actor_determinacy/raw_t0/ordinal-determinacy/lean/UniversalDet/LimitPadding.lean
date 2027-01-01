import UniversalDet.LimitSupported

/-!
# Using a presentation before the tower is complete

To use the same countable-hull construction at a successor, keep the
verified segment up to K and hold it constant above K. The additional
approximation tests are identities. This does not assume the recursion
step, the approximation property of its output or any Build for the
padded sequence. A frame chosen strictly above K has ground E K.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order

variable {Ω : Cardinal.{0}} {φ : Rule} {E : Ord → Z} {K : Ord}

def padded (E : Ord → Z) (K i : Ord) := E (min i K)

def padBound (Ω : Cardinal.{0}) (E : Ord → Z) (K i : Ord) :=
  if i < K then bound Ω E i else 0

theorem Ready.pad (h : Ready Ω E K) (build : Build E φ K) (v : Vopenka Ω) :
    Tower Ω.ord (padded E K) (padBound Ω E K) := by
  have s := h.segment build
  have lim := Cardinal.isSuccLimit_ord v.1.aleph0_lt.le
  refine ⟨lim,fun i _ => (h.stage _ (min_le_right i K)).same,?_,?_⟩
  · intro i _
    unfold padBound
    split
    · exact (bound_spec (h.earlier i ‹i < K›)).1
    · exact lim.pos
  intro a _
  refine ⟨rfl,?_,fun i _ => (h.stage _ (min_le_right i K)).model,?_,?_⟩
  · intro i j ij _
    exact s.descend (min_le_min_right K ij) (min_le_right j K)
  · intro i _ li x
    refine ⟨fun hx j hj => s.descend (min_le_min_right K hj.le)
      (min_le_right i K) hx,?_⟩
    intro w
    rcases le_or_gt i K with k|k
    · unfold padded
      rw [min_eq_left k]
      apply (s.limit i k li x).mpr
      intro j hj
      simpa only [padded,min_eq_left (hj.trans_le k).le] using w j hj
    · unfold padded
      rw [min_eq_right k.le]
      simpa only [padded,min_self] using w K k
  intro i _
  unfold padded padBound
  split
  · rename_i hi
    rw [min_eq_left hi.le,min_eq_left (show i+1 ≤ K from succ_le_iff.mpr hi)]
    exact s.earlier i hi
  · rename_i hi
    have k := le_of_not_gt hi
    rw [min_eq_right k,min_eq_right (show K ≤ i+1 from k.trans (lt_succ i).le)]
    exact ⟨fun _ e => (not_lt_of_ge bot_le e).elim,E K,fun _ x => x,fun _ hx _ _ => hx⟩

theorem Ready.padding (h : Ready Ω E K) (build : Build E φ K)
    (start : E 0 = vonNeumann Ω.ord) (v : Vopenka Ω) (hk : K < Ω.ord) :
    ∃ J > K, Frame Ω.ord (padded E K) (padBound Ω E K) J ∧ padded E K J = E K := by
  have t := h.pad build v
  obtain ⟨J,lt,s,small⟩ := controlled_above v (padded E K) (fun _ => False)
    (padBound Ω E K) t.small hk
  refine ⟨J,lt,⟨t,s.1,s.2.1,small,?_⟩,by rw [padded,min_eq_right lt.le]⟩
  intro b hb
  obtain ⟨η,hi,_,ζ,hζ,q,e,hg⟩ := s.2.2.2 b hb
  rw [show padded E K 0 = vonNeumann Ω.ord from by rw [padded,min_eq_left (show 0 ≤ K from bot_le),start]]
  exact ⟨η,hi,ζ,hζ,_,q,e,hg⟩

end
end UniversalDet.Limit
