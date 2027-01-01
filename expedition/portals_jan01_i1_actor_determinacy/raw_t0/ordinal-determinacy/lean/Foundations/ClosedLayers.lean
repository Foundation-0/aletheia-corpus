import Foundations.ClosedCorrect

/-! What is needed from the projection of a local generic. The
second closed order may be arbitrarily large. It suffices that its
extension agrees with the ambient model through the indicated rank. -/
namespace UniversalDet.Foundations.Sealing
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Berkeley
variable {D M V W X A S B C Y P R t g : Z} {δ κ η α : Ord}

def ClosedExtension (D W : Z) :=
  ∃ P R t g, Forcing.Base D P R ∧ IsTop P R t ∧ LiteralClosed D P R ∧
    Generic D P R g ∧ W = extension D g

def Layers (D V : Z) (δ : Ord) :=
  ∀ A ∈ V, A.rank < δ → ∃ W, W ⊆ V ∧ A ∈ W ∧ ClosedStep D W δ ∧
    ∃ U, ClosedExtension W U ∧ rankIn U δ = rankIn V δ

theorem ClosedStep.forget (h : ClosedStep D W δ) : ClosedExtension D W := by
  obtain ⟨_,_,_,_,b,t,c,_,g,rfl⟩ := h
  exact ⟨_,_,_,_,b,t,c,g,rfl⟩

theorem ClosedExtension.facts (h : ClosedExtension D W) (d : ModelsZFC D)
    (ds : UnboundedSupercompacts D) (cnt : (D : Set Z).Countable) :
    D ⊆ W ∧ OldPlays D W ∧ ModelsZFC W ∧ UnboundedSupercompacts W ∧ (W : Set Z).Countable ∧
      ∀ α : Ord, α.toZFSet ∈ W → α.toZFSet ∈ D := by
  obtain ⟨_,_,_,g,b,_,cl,gen,rfl⟩ := h
  exact ⟨b.ground gen,b.old (dc_zfc d) cl gen (eval_extension _ _),b.zfc gen d.2,
    unbounded_preserved b gen ds,extension_countable cnt g,fun _ => old_ordinal b⟩

theorem ClosedExtension.correct (h : ClosedExtension D W) (supply : Functions) (d : ModelsZFC D)
    (ds : UnboundedSupercompacts D) (cnt : (D : Set Z).Countable)
    (hx : X ∈ D) (ha : A ∈ D) (sub : A ⊆ CountableIn D X) (c : OnClub W X A) : OnClub D X A := by
  obtain ⟨P,R,t,g,b,ht,cl,gen,rfl⟩ := h
  have y : (max X.rank P.rank).toZFSet ∈ D := by
    rcases le_total X.rank P.rank with r|r
    · rw [max_eq_right r]; exact d.1.rankOrdinal b.order.conditions
    · rw [max_eq_left r]; exact d.1.rankOrdinal hx
  obtain ⟨κ,l,sk⟩ := ds _ y
  obtain ⟨s,_⟩ := supply D d cnt ds κ sk
  obtain ⟨x,p⟩ := max_lt_iff.mp l
  exact total_correct d cnt (sk.2.1.limit d.1 sk.1.le) s b ht (Persist.Total.closed d b cl)
    p gen _ hx x _ ha sub c

theorem old_above (v : ModelsZFC V) (w : ModelsZFC W) (sub : D ⊆ W) (inc : W ⊆ V)
    (ord : ∀ α : Ord, α.toZFSet ∈ W → α.toZFSet ∈ D)
    (old : OldPlays D V) : OldPlays W V := by
  intro X hx p hp
  obtain ⟨Y,hy,o,e,he⟩ := Listing.wellorder w.1 w.2 hx
  have yd : Y ∈ D := by rw [← o.toZFSet_rank_eq] at hy ⊢; exact ord _ hy
  exact through_onto v w.1 inc hx hy he (Bounds.bijection e).1
    (fun q h => sub (old _ yd q h)) (fun n => (p n).val) (fun n => (p n).property) hp

end
end UniversalDet.Foundations.Sealing
