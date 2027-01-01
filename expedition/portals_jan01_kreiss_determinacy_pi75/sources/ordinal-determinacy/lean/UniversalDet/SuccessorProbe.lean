import UniversalDet.SuccessorReindex

/-!
# One bounded comparison height

The codomain Y is a fixed nonempty ordinal. The support is an ordinal
of D below δ. Visibility asks for the graph in the particular model.
All generic values used in the comparison are actual ordinals of that
model.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing Iteration Order
variable {M P R g D Y X : Z} {δ α : Ord}

theorem old_ordinal (b : Base M P R) (h : α.toZFSet ∈ extension M g) :
    α.toZFSet ∈ M := by
  obtain ⟨τ,hτ,k⟩ := (eval_extension _ _ _).mp h
  have le := val_rank g τ
  rw [k,Ordinal.rank_toZFSet] at le
  have mem := b.model.rankOrdinal hτ
  rcases le.eq_or_lt with rfl|lt
  · exact mem
  exact b.model.trans _ mem (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)

structure Probe (D Y : Z) (δ : Ord) where
  support : Z
  graph : Z
  inside : support ∈ D
  small : support.rank < δ
  fn : IsFunc (CountableIn D support) Y graph

def Probe.Visible (f : Probe D Y δ) (M : Z) := f.graph ∈ M

theorem Probe.bounded (f : Probe D Y δ) (lim : IsSuccLimit δ) (lt : Y.rank < δ) :
    f.graph.rank < δ :=
  (rank_mono f.fn.1).trans_lt (rank_prod_lt lim (rank_countable_lt D lim f.small) lt)

structure Board (D Y : Z) (δ : Ord) (M : Z) where
  ground : ModelsZF D
  model : ModelsZFC M
  count : (M : Set Z).Countable
  sub : D ⊆ M
  old : OldPlays D M
  limit : IsSuccLimit δ
  bound : Y ∈ D
  ordinal : Y.IsOrdinal
  inhabited : Y.Nonempty
  tower : OrdinaryTower M δ

namespace Board
variable (b : Board D Y δ M)

def score (f : Probe D Y δ) (k : b.tower.Index) : Ord := by
  classical
  let j := b.tower.images k
  exact if h : ∃! z, pair (imageSupport j.map f.support) z ∈ j.map f.graph then
    h.exists.choose.rank else 0

def RepresentsAt (f : Probe D Y δ) (α : Ord) :=
  ∀ k : b.tower.Index, b.score f k = α

def Constant (f : Probe D Y δ) := ∃ α, b.RepresentsAt f α

include b in
theorem same (hx : X ∈ D) : CountableIn M X = CountableIn D X :=
  same_countable b.ground b.sub b.old hx

theorem domain (f : Probe D Y δ) (k : b.tower.Index) :
    imageSupport (b.tower.images k).map f.support ∈
      (b.tower.images k).map (CountableIn D f.support) := by
  rw [← b.same f.inside]
  exact b.tower.domain _ (b.sub f.inside) f.small k

theorem lifted {f : Probe D Y δ} (hf : f.Visible M) (k : b.tower.Index) :
    let j := b.tower.images k
    IsFunc (j.map (CountableIn D f.support)) (j.map Y) (j.map f.graph) := by
  let j := b.tower.images k
  have code : Expressible (fun _ (v : Fin 3 → Z) => IsFunc (v 0) (v 1) (v 2)) := by firstOrder
  have hv : InModel M ![CountableIn D f.support,Y,f.graph] :=
    by intro i; fin_cases i
       · exact b.sub (countable_in b.ground f.inside)
       · exact b.sub b.bound
       · exact hf
  exact (code.transfer j.elem b.model.1.trans j.trans _ hv).mp f.fn

theorem score_entry {f : Probe D Y δ} (hf : f.Visible M) (k : b.tower.Index) :
    let j := b.tower.images k
    pair (imageSupport j.map f.support) (b.score f k).toZFSet ∈ j.map f.graph := by
  let j := b.tower.images k
  have fn := b.lifted hf k
  have h := fn.2 _ (b.domain f k)
  have l := h.exists.choose_spec
  have ord := (maps_ordinal j.elem b.model.1.trans j.trans (b.sub b.bound) b.ordinal).mem
    (pair_mem_prod.mp (fn.1 l)).2
  dsimp only [score]
  rw [dite_eq_left h,ord.toZFSet_rank_eq]
  exact l

theorem score_lt {f : Probe D Y δ} (hf : f.Visible M) (k : b.tower.Index) :
    (b.score f k).toZFSet ∈ (b.tower.images k).map Y :=
  (pair_mem_prod.mp ((b.lifted hf k).1 (b.score_entry hf k))).2

theorem score_old {f : Probe D Y δ} (hf : f.Visible M) (k : b.tower.Index) :
    (b.score f k).toZFSet ∈ M :=
  old_ordinal b.tower.base (b.tower.target k
    ((b.tower.images k).trans _ ((b.tower.images k).elem.maps (b.sub b.bound)) (b.score_lt hf k)))

theorem rep_iff {f : Probe D Y δ} (hf : f.Visible M) :
    b.RepresentsAt f α ↔ Represents b.tower f.support f.graph α.toZFSet := by
  constructor
  · intro rep k
    rw [← rep k]
    exact b.score_entry hf k
  intro r k
  exact Ordinal.toZFSet_injective
    (((b.lifted hf k).2 _ (b.domain f k)).unique (b.score_entry hf k) (r k))

theorem some_index : Nonempty b.tower.Index := b.tower.system.some_index b.count

end Board
end
end UniversalDet.Successor
