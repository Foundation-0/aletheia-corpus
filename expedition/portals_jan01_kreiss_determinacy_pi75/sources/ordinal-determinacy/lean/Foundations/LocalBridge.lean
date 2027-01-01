import Foundations.SealedModel

/-! A local extension of the smaller universe. Only the indicated
ordinal set or comparison graph must be in this particular extension.
The hypotheses are verified separately for closed forcing. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}
variable {s : OrdinaryTower D δ} {u : OrdinaryTower V δ}

structure Bridge (D W : Z) (δ : Ord) (s : OrdinaryTower D δ) (u : OrdinaryTower W δ)
    : Prop where
  model : ModelsZFC W
  count : (W : Set Z).Countable
  sub : D ⊆ W
  old : OldPlays D W
  stable : Persist.Stable s u
  least : ∀ Y ∈ D, Y.IsOrdinal → Y.Nonempty →
    ∀ b : Board D Y δ D, b.tower = s → Persist.LeastUpper (M := W) b
  image : ∀ Y ∈ D, Y.IsOrdinal → ∀ k j, (u.images k).map Y = (s.images j).map Y
  descend : ∀ S, OrdSet W S → Fixed u S → S ∈ D

def Local (s : OrdinaryTower D δ) (V : Z) :=
  ∀ A ∈ V, A.rank < δ → ∃ W, W ⊆ V ∧ OldPlays W V ∧ StationaryBelow W V δ ∧
    A ∈ W ∧ ∃ w, Bridge D W δ s w

theorem small_graph (d : ModelsZF D) (sd : SupercompactIn D δ)
    (hy : Y ∈ D) (l : Y.rank < δ) (f : Probe D Y δ) : f.graph.rank < δ := by
  have k := Magidor.cut d sd
  have a : f.support ∈ rankIn D δ := rankIn_iff.mpr ⟨f.inside,f.small⟩
  have c : CountableIn D f.support ∈ rankIn D δ := by
    rw [Cross.same k a]
    exact countable_in k a
  exact (rank_mono f.fn.1).trans_lt
    (rankIn_iff.mp (k.product c (rankIn_iff.mpr ⟨hy,l⟩))).2

theorem local_least (b : Board D Y δ D) (sc : SupercompactIn D δ) (l : Y.rank < δ)
    (loc : Local b.tower V) : Persist.LeastUpper (M := V) b := by
  rintro f hf c g hg bounds
  obtain ⟨W,wv,old,stat,gw,u,p⟩ := loc _ hg (small_graph b.ground sc b.bound l g)
  let w : Board D Y δ W := ⟨b.ground,p.model,p.count,p.sub,p.old,b.limit,
    b.bound,b.ordinal,b.inhabited,u⟩
  have k : GH false W f g := by
    apply p.least Y b.bound b.ordinal b.inhabited b rfl f hf c g gw
    intro t ht r h
    have hx := b.ground.un t.inside g.inside
    have lt := (rank_union _ _).trans_lt (max_lt t.small g.small)
    refine stat _ (p.sub hx) lt _ (w.comparison_in true (f := t) (g := g) (p.sub ht) gw)
      ?_ (bounds t ht r h)
    rw [w.same hx]
    exact sep_subset
  exact Persist.club_up p.model.1 wv old (p.sub (b.ground.un f.inside g.inside)) k

theorem preserve (b : Board D Y δ D) (c : Board D Y δ V)
    (sc : SupercompactIn D δ) (l : Y.rank < δ) (loc : Local b.tower V)
    (r : RepresentsAll b.tower) (t : RepresentsAll c.tower)
    {f : Probe D Y δ} (hf : f.Visible D) (e : b.RepresentsAt f α) : c.RepresentsAt f α := by
  obtain ⟨j⟩ := b.some_index
  exact Persist.preserve b c sc.2.1.1 r t (local_least b sc l loc) hf ((e j) ▸ b.score_old hf j) e

end
end UniversalDet.Foundations.Sealing
