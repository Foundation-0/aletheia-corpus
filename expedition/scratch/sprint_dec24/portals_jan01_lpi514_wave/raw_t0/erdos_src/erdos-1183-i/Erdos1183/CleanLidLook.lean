import Erdos1183.CleanLidStore

/-!
Stocks and inventories agree whenever their old slab views agree.
A stock is valid on the entire slab or the inventory is empty on
both histories.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S T : Finset ℕ} {R Q : Record} {r : Ray} {c : Cut}
    {A U D B i m h : ℕ}

theorem stock_transfer (hu : 2*A ≤ U) (hd : assign U ≤ D) (hb : nextEpoch U ≤ B)
    (he : Record.view T (R.before D B) = Record.view T (Q.before D B)) :
    stock P T A U R i m h ⊆ stock P T A U Q i m h := by
  intro r hr
  obtain ⟨hi,hm,hf,ha,hi',hq,c,hc,he'⟩ := mem_stock.mp hr
  refine mem_stock.mpr ⟨hi,hm,hf,ha,hi',hq,c,hc,?_⟩
  have hd' := (assign_mono ((epoch_le hf.active).trans (hi.le.trans
    (hi'.le.trans hu)))).trans hd
  exact (Record.earlier_amount
    (fun j => Record.view_iff.mp he.symm _ (hf.toFits.covers j)) hd' hb c).trans he'

theorem stock_equal (hu : 2*A ≤ U) (hd : assign U ≤ D) (hb : nextEpoch U ≤ B)
    (he : Record.view T (R.before D B) = Record.view T (Q.before D B)) :
    stock P T A U R = stock P T A U Q :=
  funext fun _ => funext fun _ => funext fun _ => Subset.antisymm
    (stock_transfer hu hd hb he) (stock_transfer hu hd hb he.symm)

theorem Counted.transfer (a : Counted P T A U R)
    (hu : 2*A ≤ U) (hd : assign U ≤ D) (hb : nextEpoch U ≤ B)
    (he : Record.view T (R.before D B) = Record.view T (Q.before D B)) :
    Counted P T A U Q := by
  unfold Counted
  rw [← stock_equal (P := P) hu hd hb he]
  exact a

theorem inventory_equal (ht : T ⊆ S)
    (hu : 2*A ≤ U) (hd : assign U ≤ D) (hb : nextEpoch U ≤ B)
    (he : Record.view T (R.before D B) = Record.view T (Q.before D B)) :
    (inventory ht A U R : Recall P S A U) = inventory ht A U Q := by
  have hv : Counted P T A U R ↔ Counted P T A U Q :=
    ⟨fun a => a.transfer hu hd hb he,fun a => a.transfer hu hd hb he.symm⟩
  have hw : ∀ a b : Recall P S A U, a.rows = b.rows → a = b := by
    rintro ⟨a,_,_⟩ ⟨b,_,_⟩ h
    cases h
    rfl
  refine hw _ _ ?_
  simp only [inventory,hv,stock_equal (P := P) hu hd hb he]

end
end Erdos1183.World.Lid
