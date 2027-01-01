import Foundations.PairTruth

/-! Evaluation of old and new functions on seeds of the lifted
elementary map. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}
open GHCode
variable {s : OrdinaryTower M δ} {k : s.Index} {l : Image V}

structure Lift (s : OrdinaryTower M δ) (k : s.Index) (l : Image V) : Prop where
  model : ModelsZF V
  target : ModelsZFC l.target
  sub : M ⊆ V
  old : OldPlays M V
  fix : ∀ x ∈ M, l.map x = (s.images k).map x
  inc : (s.images k).target ⊆ l.target
  lim : IsSuccLimit δ

theorem master_image (m : ModelsZFC M) (b : Base M P R) (cl : Total M P R)
    (lim : IsSuccLimit δ) (s : OrdinaryTower M δ) (k : s.Index)
    (mq : Master M P R (s.images k) q)
    (gen : Generic (s.images k).target ((s.images k).map P) ((s.images k).map R) h)
    (qh : q ∈ h) :
    ∃ l : Image (extension M (pull P R (s.images k) q)), Lift s k l ∧
      l.target = extension (s.images k).target h ∧
      ∀ n ∈ M, l.map (val (pull P R (s.images k) q) n) = val h ((s.images k).map n) := by
  have n := target_model m (s.images k)
  have d := master_lift b n.1 mq gen qh
  obtain ⟨u,e,fix,ev⟩ := lift_image d
  exact ⟨u,⟨b.zf d.generic,e.symm ▸ d.tgt.zfc gen n.2,b.ground d.generic,
    cl.old b d.generic,fix,
    by rw [e]; exact d.tgt.ground gen,lim⟩,e,ev⟩

def raiseProbe (m : ModelsZF M) (sub : M ⊆ V) (old : OldPlays M V)
    (f : Probe M Y δ) : Probe V Y δ :=
  ⟨_,f.graph,sub f.inside,f.small,by rw [same_countable m sub old f.inside]; exact f.fn⟩

namespace Lift
variable (d : Lift s k l)
include d

theorem domain (hx : X ∈ M) (lt : X.rank < δ) :
    imageSupport l.map X ∈ l.map (CountableIn M X) := by
  have m := s.base.model
  rw [same_seed m d.fix hx,d.fix _ (countable_in m hx)]
  exact s.domain _ hx lt k

theorem club {C : Z} (hx : X ∈ M) (lt : X.rank < δ) (c : ClosedUnbounded V X C) :
    imageSupport l.map X ∈ l.map C := by
  have m := s.base.model
  have a := seed_lifted m s k l d.fix d.inc hx lt
  apply club_point d.model l d.target (d.sub hx) c _ a
  rw [same_countable m d.sub d.old hx]
  exact (countable_parts (seed_lifted m s k l d.fix d.inc (countable_in m hx)
    (rank_countable_lt M d.lim lt))).1

theorem entry {f : Probe M Y δ} (hf : f.Visible M) {a : Z}
    (r : Represents s f.support f.graph a) :
    pair (imageSupport l.map f.support) a ∈ l.map f.graph := by
  rw [same_seed s.base.model d.fix f.inside,d.fix _ hf]
  exact r k

theorem fn {F : Z} (hx : X ∈ M) (hy : Y ∈ M) (hf : F ∈ V)
    (fn : IsFunc (CountableIn M X) Y F) :
    IsFunc (l.map (CountableIn M X)) (l.map Y) (l.map F) := by
  have code : Expressible (fun _ (z : Fin 3 → Z) => IsFunc (z 0) (z 1) (z 2)) := by firstOrder
  exact (code.transfer l.elem d.model.trans l.trans ![CountableIn M X,Y,F] (by
    intro i; fin_cases i; exact d.sub (countable_in s.base.model hx); exact d.sub hy; exact hf)).mp fn

theorem evaluate {F : Z} (hx : X ∈ M) (lt : X.rank < δ) (hy : Y ∈ M)
    (o : Y.IsOrdinal) (hf : F ∈ V) (fn : IsFunc (CountableIn M X) Y F) :
    ∃ β : Ord, β.toZFSet ∈ l.map Y ∧ pair (imageSupport l.map X) β.toZFSet ∈ l.map F := by
  have h := d.fn hx hy hf fn
  obtain ⟨z,w,_⟩ := h.2 _ (d.domain hx lt)
  have a := (pair_mem_prod.mp (h.1 w)).2
  have e := (maps_ordinal l.elem d.model.trans l.trans (d.sub hy) o).mem a
  exact ⟨z.rank,by rwa [e.toZFSet_rank_eq],by rwa [e.toZFSet_rank_eq]⟩

end Lift
end
end UniversalDet.Foundations.Persist
