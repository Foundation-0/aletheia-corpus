import UniversalDet.LimitUnbounded
import UniversalDet.LimitDirect
import UniversalDet.LimitProcess

/-!
# The two parts of the direct-limit rule

Direct tests the absence of cofinal maps from small ranks. In the
restoration it is used together with bounds on every earlier stage.
At an elementary cut all earlier values of the recursion lie below
the cut, so neither the low-code test nor the projection test needs
to be assumed at a nonreflecting ordinal.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Order
variable {Ω : Cardinal.{0}} {E : Ord → Z} {K i b : Ord} {D z : Z} {φ : Rule}
    {A : ℕ → Ord → Z} {F : Ord → Ord}

structure Reflected (D : Z) (i : Ord) : Prop extends Iteration.Direct D i where
  elem : Elementary (fun _ => False) (rankIn D i) D id

namespace Reflected
variable (h : Reflected D i)
include h

theorem big (m : ModelsZF D) : Ordinal.omega0 < i := by
  have p : Expressible (fun W (_ : Fin 0 → Z) =>
      ∃ x ∈ W, Search.Code.Listing.OrdinalTest x ∧ NoLast x) := by
    unfold Search.Code.Listing.OrdinalTest NoLast
    firstOrder
  have k : ∃ x ∈ rankIn D i, Search.Code.Listing.OrdinalTest x ∧ NoLast x :=
    (p.transfer h.elem (rankIn_trans m.trans _) m.trans Fin.elim0 (fun x => x.elim0)).mpr
      ⟨_,h.mem,Search.Code.Listing.ordinal_iff.mpr (isOrdinal_toZFSet _),(noLast_iff _).mpr h.limit⟩
  obtain ⟨x,hx,o,n⟩ := k
  have eq := (Search.Code.Listing.ordinal_iff.mp o).toZFSet_rank_eq
  have lim := (noLast_iff x.rank).mp (by rw [eq]; exact n)
  exact (Ordinal.omega0_le_of_isSuccLimit lim).trans_lt (rankIn_iff.mp hx).2

theorem process_below {r : Recurrence.Rule} (code : Recurrence.Code r)
    (m : ModelsZF D) (hz : z ∈ rankIn D i) (hb : b < i) :
    Recurrence.process r D z b.toZFSet ∈ rankIn D i := by
  have n := Down.model h.elem (rankIn_trans m.trans _) m
    (rankIn_iff.mpr ⟨m.omega_mem,(Ordinal.rank_toZFSet _).trans_lt (h.big m)⟩)
  have k := rankIn_iff.mpr ⟨m.trans _ h.mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr hb),
    (Ordinal.rank_toZFSet _).trans_lt hb⟩
  have e := Recurrence.process_map code n m h.elem hz (isOrdinal_toZFSet b) k
    (isOrdinal_toZFSet b)
  exact e ▸ (Recurrence.process_spec code n hz (isOrdinal_toZFSet b) k).1

end Reflected

theorem Good.reflected (h : Good Ω E K A F i) : Reflected (E K) i :=
  ⟨h.direct K le_rfl,h.reflect K le_rfl⟩

theorem reflected_choice (v : Vopenka Ω) (r : Ready Ω E K) (hk : K < Ω.ord)
    (pre : Prefix Ω A (Reflected (E K))) (Q : Z → Prop)
    (small : ∀ i < Ω.ord, F i < Ω.ord) (hb : b < Ω.ord) :
    ∃ δ > b, Chosen Ω E K A F Q δ := by
  obtain ⟨δ,lt,p⟩ := r.points v hk (indexed A (mark (Good Ω E K A F) Q)) F small hb
  obtain ⟨R,u⟩ := p.witnesses
  exact ⟨δ,lt,⟨u.1,p.above,u.initial,u.inaccessible,p.closed,p.prior,p.reflect,p.direct,
    pre.chain u ⟨p.direct K le_rfl,p.reflect K le_rfl⟩⟩,R,u⟩

theorem reflected_links (v : Vopenka Ω) (r : Ready Ω E K) (hk : K < Ω.ord)
    (build : Build E φ K) (start : E 0 = vonNeumann Ω.ord)
    (pre : Prefix Ω A (Reflected (E K))) (Q : Z → Prop)
    (ranks : ∀ t < Ω.ord, A 2 t = rankIn (E K) t)
    (small : ∀ t < Ω.ord, F t < Ω.ord) :
    RankLinks Ω.ord (E K) (Good Ω E K A F) := by
  intro a ha
  obtain ⟨δ,lt,k,R,h⟩ := reflected_choice v r hk pre Q small ha
  refine ⟨δ,lt,k.upper,k,?_⟩
  intro η hη
  obtain ⟨b₀,above,s,_⟩ := reflected_choice v r hk pre Q small (max_lt k.upper hη)
  obtain ⟨lo,hi⟩ := max_lt_iff.mp above
  obtain ⟨u,high,ou,y,oy,q,e,graph⟩ := h.2.2.2 _ (max_lt s.upper (max_lt
    (mem_vonNeumann.mp (pre.carrier _ s.upper)) (mem_vonNeumann.mp (pre.order _ s.upper))))
  obtain ⟨su,below⟩ := max_lt_iff.mp high
  obtain ⟨ca,ord⟩ := max_lt_iff.mp below
  obtain ⟨im,el⟩ := tagged_stage e ou ranks su
  have m := (preserve_good e e.src).mp k
  have t := (preserve_good e su).mp s
  have w : GroundMap Ω E K A F Q δ b₀ u y q := by
    refine ⟨k,s,ou,oy,lo,su,e.moves,m,t,⟨R,e⟩,?_,im,el,
      indexed_image e 0 su (rankIn_iff.mpr ⟨pre.carrier _ s.upper,ca⟩),
      indexed_image e 1 su (rankIn_iff.mpr ⟨pre.order _ s.upper,ord⟩),?_⟩
    · intro x hx
      apply preserve_pred e
      rw [full_cut ou]
      exact mem_vonNeumann.mpr ((rankIn_iff.mp hx).2.trans su)
    · intro X hx hr
      have seg := r.segment build
      rw [start] at seg
      exact seg.graph e graph k.prior le_rfl k.above.le
        (fun _ l => (succ_le_iff.mpr l).trans_lt k.above) hx hr
  have link := Seed.of_map w (r.stage K le_rfl)
  have jump := (Ordinal.rank_toZFSet _).symm.trans_lt (rankIn_iff.mp link.high).2
  exact ⟨b₀,hi,_,_,lo,su.trans e.moves,jump,t.upper,s,m,t,q,link⟩

end
end UniversalDet.Limit
