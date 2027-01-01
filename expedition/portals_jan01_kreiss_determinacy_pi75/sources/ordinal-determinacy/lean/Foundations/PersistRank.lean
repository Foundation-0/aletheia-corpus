import Foundations.PersistImage

/-! Induction on represented ordinals. Only the least-upper-bound
direction needs a forcing argument. All supports of new representatives
can be taken in the old model. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Search.Code.Listing Successor Forcing Iteration Order
variable {D M Y : Z} {δ α : Ord} (b : Board D Y δ D) (c : Board D Y δ M)
  {f g : Probe D Y δ}

theorem cap (hd : δ.toZFSet ∈ D) (reps : RepresentsAll c.tower)
    (h : α.toZFSet ∈ D) (lt : ∀ k, α.toZFSet ∈ (c.tower.images k).map Y) :
    ∃ g : Probe D Y δ, g.Visible M ∧ c.RepresentsAt g α := by
  obtain ⟨X,hx,η,small,e,he,onto,τ,hτ,t,ht,fn,rep⟩ := reps _ (c.sub h)
  have m := c.model.1
  have hi := c.ground.trans _ hd (Ordinal.toZFSet_mem_toZFSet_iff.mpr small)
  obtain ⟨y,hy⟩ := c.inhabited
  let F := reindex (CountableIn M η.toZFSet) X (CountableIn M X) Y e t y
  have lt' : η.toZFSet.rank < δ := by rwa [Ordinal.rank_toZFSet]
  have shape : IsFunc (CountableIn D η.toZFSet) Y F := by
    rw [← c.same hi]
    exact reindex_fn _ _ fn hy
  let q : Probe D Y δ := ⟨_,F,hi,lt',shape⟩
  have vis : q.Visible M := reindex_in m (countable_in m (c.sub hi)) hx
    (countable_in m hx) (c.sub c.bound) he ht hy
  exact ⟨q,vis,(c.rep_iff vis).mpr
    (reindex_rep c.tower (c.sub hi) lt' hx he onto ht fn hτ (c.sub c.bound) hy rep lt)⟩

def LeastUpper :=
  ∀ (f : Probe D Y δ), f.Visible D → b.Constant f →
    ∀ (g : Probe D Y δ), g.Visible M →
      (∀ (t : Probe D Y δ), t.Visible D → b.Constant t → GH true D t f → GH true M t g) →
        GH false M f g

theorem preserve (hd : δ.toZFSet ∈ D) (r : RepresentsAll b.tower) (s : RepresentsAll c.tower)
    (least : LeastUpper (M := M) b) (hf : f.Visible D) (ha : α.toZFSet ∈ D)
    (h : b.RepresentsAt f α) : c.RepresentsAt f α := by
  induction α using WellFoundedLT.induction generalizing f with
  | ind α ih =>
    have hf' : f.Visible M := c.sub hf
    have low : ∀ k, α ≤ c.score f k := by
      intro k
      by_contra! lt
      have mem := b.ground.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
      have ub : ∀ i, (c.score f k).toZFSet ∈ (b.tower.images i).map Y := by
        intro i
        have hv := b.score_lt hf i
        rw [h i] at hv
        exact (show ((b.tower.images i).map Y).IsOrdinal from by
          have e : Expressible (fun _ (v : Fin 1 → Z) => OrdinalTest (v 0)) := by
            unfold OrdinalTest
            firstOrder
          exact ordinal_iff.mp ((e.transfer (b.tower.images i).elem b.ground.trans
            (b.tower.images i).trans ![Y] (by intro j; fin_cases j; exact b.bound)).mp
            (ordinal_iff.mpr b.ordinal))).isTransitive _ hv (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
      obtain ⟨t,ht,e⟩ := GHCode.represent b hd r mem ub
      have old : GH true D t f := (b.gh_iff true ht hf).mpr (fun i => by
        change b.score t i < b.score f i
        rwa [e i,h i])
      have now : GH true M t f :=
        club_up b.ground c.sub c.old (b.ground.un t.inside f.inside) old
      have bad : c.score t k < c.score f k := (c.gh_iff true (f := t) (c.sub ht) hf').mp now k
      exact (ne_of_lt bad) (ih _ lt ht mem e k)
    have upper : ∀ k, α.toZFSet ∈ (c.tower.images k).map Y := by
      intro k
      have hv := c.score_lt hf' k
      rcases (low k).eq_or_lt with e|e
      · rwa [e]
      exact (show ((c.tower.images k).map Y).IsOrdinal from by
        have t : Expressible (fun _ (v : Fin 1 → Z) => OrdinalTest (v 0)) := by
          unfold OrdinalTest
          firstOrder
        exact ordinal_iff.mp ((t.transfer (c.tower.images k).elem c.model.1.trans
          (c.tower.images k).trans ![Y] (by intro j; fin_cases j; exact c.sub c.bound)).mp
          (ordinal_iff.mpr c.ordinal))).isTransitive _ hv (Ordinal.toZFSet_mem_toZFSet_iff.mpr e)
    obtain ⟨g,hg,e⟩ := cap c hd s ha upper
    have top : GH false M f g := by
      apply least f hf ⟨_,h⟩ g hg
      rintro t ht ⟨β,w⟩ small
      obtain ⟨i⟩ := b.some_index
      have lt : b.score t i < b.score f i := (b.gh_iff true ht hf).mp small i
      rw [w i,h i] at lt
      have eq := ih β lt ht (b.ground.trans _ ha (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)) w
      apply (c.gh_iff true (f := t) (c.sub ht) hg).mpr
      intro k
      change c.score t k < c.score g k
      rwa [eq k,e k]
    intro k
    have le : c.score f k ≤ c.score g k := (c.gh_iff false hf' hg).mp top k
    rw [e k] at le
    exact le.antisymm (low k)

end
end UniversalDet.Foundations.Persist
