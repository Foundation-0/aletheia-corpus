import VerificationMaster.Compare

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

variable (b : Board M Y δ M)
include b

theorem image (r : Kind) (a : L ∈ M) (h : L.rank < δ)
    (l : f.support ⊆ L) (u : g.support ⊆ L) (hf : f.Visible M) (hg : g.Visible M) (k : b.tower.Index) :
    imageSupport (b.tower.images k).map L ∈ (b.tower.images k).map (boardTest r L f g) ↔
      r.test (b.score f k).toZFSet (b.score g k).toZFSet := by
  let j := b.tower.images k
  have m := b.ground
  have c : Expressible (fun _ (v : Fin 9 → Z) =>
      ∀ s ∈ v 7, s ∈ v 8 ↔ Rows r (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) s) := by
    apply Expressible.boundedAll
    apply Expressible.iff
    · firstOrder
    apply rows_code
  have hv : InModel M ![f.support,g.support,CountableIn M f.support,CountableIn M g.support,
      f.graph,g.graph,Y,CountableIn M L,boardTest r L f g] := by
    intro i; fin_cases i
    · exact f.inside
    · exact g.inside
    · exact countable_in m f.inside
    · exact countable_in m g.inside
    · exact hf
    · exact hg
    · exact b.bound
    · exact countable_in m a
    · exact board_mem m r a b.bound hf hg
  have hit := b.tower.domain L a h k
  refine ((c.transfer j.elem m.trans j.trans _ hv).mp (fun _ p => mem_sep.trans (and_iff_right p))
    _ hit).trans ?_
  have x := restrict_seed m j f.inside a l
  have y := restrict_seed m j g.inside a u
  constructor
  · rintro ⟨s,_,t,_,w,z,p,_,q,_,ps,qt,r⟩
    obtain rfl := x.unique w
    obtain rfl := y.unique z
    obtain rfl := ((b.lifted hf k).2 _ (b.domain f k)).unique (b.score_entry hf k) ps
    obtain rfl := ((b.lifted hg k).2 _ (b.domain g k)).unique (b.score_entry hg k) qt
    exact r
  exact fun p => ⟨_,b.domain f k,_,b.domain g k,x,y,_,b.score_lt hf k,_,b.score_lt hg k,
    b.score_entry hf k,b.score_entry hg k,p⟩

theorem laws (r : Kind) (a : L ∈ M) (h : L.rank < δ)
    (l : f.support ⊆ L) (u : g.support ⊆ L) (hf : f.Visible M) (hg : g.Visible M) :
    Sieve.onClub (Sieve.inside M) L (fun s => ∃ p q v w,
      Sieve.intersect s f.support p ∧ Sieve.intersect s g.support q ∧
      Sieve.atGraph f.graph p v ∧ Sieve.atGraph g.graph q w ∧ r.test v w) ↔
      ∀ k, r.test (b.score f k).toZFSet (b.score g k).toZFSet := by
  have m := b.ground
  have t := seed_iff b.model a b.limit h b.tower (board_mem m r a b.bound hf hg) (fun _ k => sep_subset k)
  rw [←forall_congr' (image b r a h l u hf hg),←t]
  constructor
  · rintro ⟨A,c,s⟩
    have v := (club_iff m a).mp c
    exact ⟨A,v,fun _ k => mem_sep.mpr ⟨v.domain k,rows_iff.mp (s _ k)⟩⟩
  rintro ⟨A,c,s⟩
  exact ⟨A,(club_iff m a).mpr c,fun _ k => rows_iff.mpr (mem_sep.mp (s k)).2⟩

end
end VerificationMaster.GH
