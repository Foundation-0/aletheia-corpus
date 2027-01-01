import Foundations.PersistRank
import UniversalDet.LimitClosed
import UniversalDet.LimitOrder

/-! The image forcing and its suborders. -/
namespace UniversalDet.Foundations.Persist
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order
variable {M V P R p q r g h t X Y D A : Z} {δ : Ord}

def Master (M P R : Z) (j : Image M) (q : Z) :=
  q ∈ j.map P ∧ ∀ D ∈ openSets M P R, ∃ r ∈ D, relates (j.map R) q (j.map r)

theorem restrict_base (b : Base M P R) (hx : X ∈ M) (sub : X ⊆ P) :
    Base M X (induced R X) := by
  refine ⟨b.model,hx,b.model.intersection b.order.order (b.model.product hx hx),
    fun _ l => (mem_inter.mp l).2,fun _ u => Successor.imposed.mpr ⟨b.reflexive (sub u),u,u⟩,?_⟩
  intro a c d h k
  exact Successor.imposed.mpr ⟨b.chain (Successor.imposed.mp h).1 (Successor.imposed.mp k).1,
    (Successor.imposed.mp h).2.1,(Successor.imposed.mp k).2.2⟩

theorem map_base (b : Base M P R) (j : Image M) (n : ModelsZF j.target) :
    Base j.target (j.map P) (j.map R) := by
  have code : Expressible (fun _ (v : Fin 2 → Z) =>
      Limit.Thin (v 1) (v 0) ∧ (∀ x ∈ v 0, relates (v 1) x x) ∧
      ∀ x ∈ v 0, ∀ y ∈ v 0, ∀ z ∈ v 0, relates (v 1) x y → relates (v 1) y z →
        relates (v 1) x z) := by
    unfold Limit.Thin relates
    firstOrder
  have v := (code.transfer j.elem b.model.trans n.trans ![P,R] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order)).mp
      ⟨Limit.thin_iff.mpr b.order.domain,b.order.refl,fun _ _ _ _ _ _ => b.chain⟩
  have d := Limit.thin_iff.mp v.1
  refine ⟨n,j.elem.maps b.order.conditions,j.elem.maps b.order.order,d,v.2.1,?_⟩
  intro x y z k l
  exact v.2.2 _ (pair_mem_prod.mp (d k)).1 _ (pair_mem_prod.mp (d k)).2
    _ (pair_mem_prod.mp (d l)).2 k l

theorem map_closed (b : Base M P R) (j : Image M) (cl : LiteralClosed M P R) :
    LiteralClosed j.target (j.map P) (j.map R) := by
  have code : Expressible (fun W (v : Fin 3 → Z) => Limit.Lists W (v 0) (v 1) (v 2)) := by
    unfold Limit.Lists Succ
    firstOrder
  have v := (code.transfer j.elem b.model.trans j.trans ![P,R,omegaZ] (by
    intro i; fin_cases i; exact b.order.conditions; exact b.order.order; exact b.model.omega_mem)).mp
      (Limit.lists_iff.mpr cl)
  apply Limit.lists_iff.mp
  change Limit.Lists _ _ _ (j.map omegaZ) at v
  rwa [j.omega] at v

theorem rank_dense (M R : Z) (lim : IsSuccLimit δ) (hp : P.rank < δ) :
    (openSets M P R).rank < δ :=
  (rank_mono (show openSets M P R ⊆ P.powerset from
    fun _ k => (mem_inter.mp (mem_sep.mp k).1).1)).trans_lt
    ((rank_powerset _).trans_lt (lim.succ_lt hp))

theorem dense_self (b : Base M P R) : P ∈ openSets M P R :=
  openSets_iff.mpr ⟨b.order.conditions,fun _ h => h,
    fun x h => ⟨x,h,b.reflexive h⟩,fun _ _ _ h _ => h⟩

theorem seed_in (m : ModelsZF M) (j : Image M) (hx : X ∈ M) :
    imageSupport j.map X ⊆ j.map X := by
  intro x h
  obtain ⟨a,rfl⟩ := mem_range.mp h
  exact (j.elem.mem (m.trans _ hx a.property) hx).mp a.property

end
end UniversalDet.Foundations.Persist
