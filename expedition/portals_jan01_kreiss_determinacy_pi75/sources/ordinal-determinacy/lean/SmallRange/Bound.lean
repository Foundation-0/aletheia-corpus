import Literature.Indices
import Foundations.LiftCollapse
import Foundations.SectionZF
import Foundations.TowerLos

namespace VerificationMaster.SmallRange
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
variable {M D N I K A B S R X Y F G U u v s t a b z x y i j : Z} {κ α β : Ord} {ι : Type}
open Classical
set_option maxHeartbeats 1000000

open Limit.Packing

def Regular (M K : Z) := ∃ κ : Ord, K = κ.toZFSet ∧ CardinalIn M κ ∧
    Ordinal.omega0 ≤ κ ∧ Iteration.RegularBound M κ

structure Frame (M I K U : Z) : Prop where
  zfc : ModelsZFC M
  law : IsMeasure M I U
  width : K = ∅ ∨ Regular M K

def Few (M K X : Z) := K = ∅ ∨ ∃ b ∈ K, Lists M b X

theorem Few.mono (h : Few M K X) (s : Y ⊆ X) : Few M K Y := by
  rcases h with h|⟨b,h,t⟩
  · exact .inl h
  exact .inr ⟨b,h,t.adjust (fun _ k => k) s⟩

theorem Frame.model (w : Frame M I K U) : ModelsZF M := w.zfc.1

theorem Frame.dom (w : Frame M I K U) : I ∈ M := Boundary.dom w.law

theorem Frame.index (w : Frame M I K U) : K ∈ M := by
  rcases w.width with rfl|⟨κ,rfl,h,_⟩
  · exact w.model.empty
  exact h.1

theorem Frame.one (w : Frame M I K U) (h : x ∈ M) : Few M K {x} := by
  rcases w.width with rfl|⟨κ,rfl,_,k,_⟩
  · exact .inl rfl
  have b : natZ 1 ∈ κ.toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.toZFSet_mem_toZFSet_iff.mp
      (show natZ 1 ∈ Ordinal.omega0.toZFSet from natZ_in_omega 1)).trans_le k)
  refine .inr ⟨_,b,_,graph_mem w.model (natZ_mem w.model 1) (q := fun _ => x)
    (Tm.const h),?_,?_⟩
  · exact fun _ _ _ a b => (pair_graphOn.mp a).2.trans (pair_graphOn.mp b).2.symm
  intro z e
  have t := natZ_lt.mpr (show 0 < 1 by decide)
  exact ⟨_,t,pair_graphOn.mpr ⟨t,mem_singleton.mp e⟩⟩

theorem Frame.product (w : Frame M I K U) (hx : X ∈ M) (hy : Y ∈ M)
    (a : Few M K X) (b : Few M K Y) : Few M K (prod X Y) := by
  rcases w.width with rfl|⟨κ,rfl,c,k,_⟩
  · exact .inl rfl
  rcases a with h|⟨i,hi,f⟩
  · exact .inl h
  rcases b with h|⟨j,hj,g⟩
  · exact .inl h
  have m := w.model
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  obtain ⟨β,r,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
  have q := max_lt l r
  have xm := low m c.1 q
  obtain ⟨d,hd,v⟩ := smaller m c.1 k (fun _ _ h t => (packing m h t).2) q
  let s := (max α β).toZFSet
  have fi := f.adjust (sub (le_max_left α β)) (fun _ e => e)
  have gj := g.adjust (sub (le_max_right α β)) (fun _ e => e)
  obtain ⟨F,hf,u,t⟩ := fi
  obtain ⟨G,hg,y,z⟩ := gj
  let P := prod s s
  let B := prod X Y
  let R := (prod P B).sep fun a => ∃ i ∈ s, ∃ j ∈ s, ∃ x ∈ X, ∃ y ∈ Y,
    a = pair (pair i j) (pair x y) ∧ pair i x ∈ F ∧ pair j y ∈ G
  have bm := m.product hx hy
  have pm : P ∈ M := m.product xm xm
  have rm : R ∈ M := by unfold R; apply Rel.sep m (m.product pm bm); model
  refine .inr ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr hd,v.chain ⟨R,rm,?_,?_⟩ m (low m c.1 hd) pm bm⟩
  · intro i x y a b
    obtain ⟨_,_,_,_,_,_,_,_,e,r,t⟩ := (mem_sep.mp a).2
    obtain ⟨_,_,_,_,_,_,_,_,l,h,k⟩ := (mem_sep.mp b).2
    obtain ⟨q,rfl⟩ := pair_inj.mp e
    obtain ⟨p,rfl⟩ := pair_inj.mp l
    obtain ⟨rfl,rfl⟩ := pair_inj.mp (q.symm.trans p)
    rw [u r h,y t k]
  intro a ha
  obtain ⟨x,l,b,r,rfl⟩ := mem_prod.mp ha
  obtain ⟨i,h,v⟩ := t _ l
  obtain ⟨j,d,a⟩ := z _ r
  have e := pair_mem_prod.mpr ⟨h,d⟩
  exact ⟨_,e,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨e,pair_mem_prod.mpr ⟨l,r⟩⟩,i,h,j,d,x,l,b,r,rfl,v,a⟩⟩

end
end VerificationMaster.SmallRange
