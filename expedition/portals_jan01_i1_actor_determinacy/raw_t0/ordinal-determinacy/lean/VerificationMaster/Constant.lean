import VerificationMaster.Laws

namespace VerificationMaster.GH
noncomputable section
open ZFSet UniversalDet SieveTransport Search.Code Search.Code.Small Successor Foundations
variable {M I U J W F A B X Y R x y H T D S C L G : Z} {δ κ η α β : Ord} {f g : Probe M Y δ}

variable (b : Board M Y δ M) (d : δ.toZFSet ∈ M) (reps : RepresentsAll b.tower)
include b d reps
/-- Keep the ordinal support of the GHCode.represent construction explicit. -/
theorem represent (h : α.toZFSet ∈ M) (lt : ∀ k, α.toZFSet ∈ (b.tower.images k).map Y) :
    ∃ f : Probe M Y δ, Good f ∧ b.RepresentsAt f α := by
  obtain ⟨X,hx,η,small,e,he,onto,τ,hτ,g,hg,fn,rep⟩ := reps _ h
  have m := b.ground
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr small
  have hi := m.trans _ d a
  obtain ⟨y,hy⟩ := b.inhabited
  let F := reindex (CountableIn M η.toZFSet) X (CountableIn M X) Y e g y
  have lt' : η.toZFSet.rank < δ := by rwa [Ordinal.rank_toZFSet]
  let q : Probe M Y δ := ⟨_,F,hi,lt',reindex_fn _ _ fn hy⟩
  have vis : q.Visible M := reindex_in m (countable_in m hi) hx (countable_in m hx) b.bound he hg hy
  exact ⟨q,⟨vis,a⟩,(b.rep_iff vis).mpr
    (reindex_rep b.tower hi lt' hx he onto hg fn hτ b.bound hy rep lt)⟩

theorem constant_step (hf : Good f) (c : b.RepresentsAt f α)
    (step : ∀ g : Probe M Y δ, Good g → ∀ β < α, b.RepresentsAt g β → g.graph ∈ H) :
    Sieve.constantStep (Sieve.inside M) δ.toZFSet Y H f.graph := by
  have m := b.ground
  refine ⟨⟨_,given m hf⟩,?_⟩
  rintro G ⟨I,h⟩ a
  obtain ⟨g,v,rfl,_⟩ := parse m d h
  obtain ⟨k,p⟩ := (possible b d v hf).mp a
  have l := p.trans_eq (c k)
  have q (i) : (b.score g k).toZFSet ∈ (b.tower.images i).map Y := by
    let t := b.tower.images i
    have o := Iteration.maps_ordinal t.elem m.trans t.trans b.bound b.ordinal
    exact o.isTransitive _ (b.score_lt hf.1 i)
      (Ordinal.toZFSet_mem_toZFSet_iff.mpr (l.trans_eq (c i).symm))
  obtain ⟨y,r,s⟩ := represent b d reps (b.score_old v.1 k) q
  exact ⟨_,step y r _ l s,⟨_,given m r⟩,(below b d r hf).mpr
    (fun i => (s i).trans_lt (l.trans_eq (c i).symm)),(agree b d v r).mpr ⟨k,(s k).symm⟩⟩

theorem stable (hf : Good f) (c : b.Constant f) :
    Sieve.stable (Sieve.inside M) δ.toZFSet Y f.graph := by
  refine ⟨⟨_,given b.ground hf⟩,?_⟩
  intro H _ closed
  obtain ⟨α,a⟩ := c
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    exact closed _ (constant_step b d reps hf a fun g h β l q => ih β l h q)

end
end VerificationMaster.GH
