import Foundations.TowerNormal

/-! Coherent filters on the ground subsets of each countable-subset
space. A set belongs precisely when the pair condition belongs to g. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

structure Run (M : Z) (κ : Ord) (g : Z) : Prop where
  model : ModelsZFC M
  card : SupercompactIn M κ
  gen : Generic M (space M κ) (order M κ) g

theorem thin_below (m : ModelsZF M) (hp : pair X A ∈ space M κ)
    (hq : pair X B ∈ space M κ) (k : A ⊆ B) :
    relates (order M κ) (pair X A) (pair X B) := by
  have h := (positive_of_pair m hp).2
  refine (below m hp hq).mpr ⟨fun _ t => t,?_⟩
  intro a ha
  rw [trace_self (countable_parts (h.domain ha)).2]
  exact k ha

theorem pull_iff (h : a ∈ V) : a ∈ Projection.pull V X A ↔ a ∩ X ∈ A := by
  refine ⟨fun k => ?_,fun k => mem_sep.mpr ⟨h,_,k,trace⟩⟩
  obtain ⟨b,hb,r⟩ := (mem_sep.mp k).2
  rwa [trace.unique r]

theorem expand (m : ModelsZFC M) (sk : SupercompactIn M κ) (hy : Y ∈ rankIn M κ)
    (hp : pair X A ∈ space M κ) (s : X ⊆ Y) :
    relates (order M κ) (pair Y (Projection.pull (CountableIn M Y) X A)) (pair X A) := by
  obtain ⟨hx,u⟩ := positive_of_pair m.1 hp
  have h := u.lift m (low hx) (low hy) s
  exact (below m.1 (h.condition m.1 sk hy) hp).mpr
    ⟨s,fun _ k => (pull_iff (h.domain k)).mp k⟩

theorem cone_mem (m : ModelsZF M) (hp : A ∈ M) (hr : B ∈ M) (hs : S ∈ M) :
    A.sep (fun p => ∃ q ∈ S, relates B p q) ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ q ∈ v (some 0), pair (v none) q ∈ v (some 1)) := by firstOrder
  exact e.sep m hp ![S,B] (by intro i; fin_cases i; exact hs; exact hr)

namespace Run
variable (u : Run M κ g)
include u

theorem forcing : Base M (space M κ) (order M κ) := base u.model.1 u.card.2.1.1

theorem hit (hs : S ∈ M) (hp : p ∈ g) (k : ∀ q ∈ space M κ, relates (order M κ) q p →
    ∃ r ∈ space M κ, relates (order M κ) r q ∧ ∃ t ∈ S, relates (order M κ) r t) :
    ∃ t ∈ S, t ∈ g := by
  have b := u.forcing
  obtain ⟨r,hr,l⟩ := b.below u.gen
    (cone_mem u.model.1 b.order.conditions b.order.order hs) hp (by
      intro q hq e
      obtain ⟨r,w,t,y⟩ := k _ hq e
      exact ⟨_,mem_sep.mpr ⟨w,y⟩,t⟩)
  obtain ⟨t,ht,e⟩ := (mem_sep.mp l).2
  exact ⟨_,ht,u.gen.upward _ hr _ (b.right e) e⟩

theorem parts (k : pair X A ∈ g) : X ∈ rankIn M κ ∧ Positive M X A :=
  positive_of_pair u.model.1 (u.gen.cond _ k)

theorem pushes (h : pair Y B ∈ g) (hx : X ∈ rankIn M κ) (s : X ⊆ Y)
    (ha : A ∈ M) (d : A ⊆ CountableIn M X) (k : ∀ b ∈ B, b ∩ X ∈ A) : pair X A ∈ g := by
  obtain ⟨hy,t⟩ := u.parts h
  have p := (t.down u.model (low hx) (low hy) s ha d k).condition u.model.1 u.card hx
  exact u.gen.upward _ h _ p ((below u.model.1 (u.gen.cond _ h) p).mpr ⟨s,k⟩)

theorem larger (h : pair X A ∈ g) (hb : B ∈ M) (d : B ⊆ CountableIn M X)
    (s : A ⊆ B) : pair X B ∈ g := by
  obtain ⟨hx,t⟩ := u.parts h
  refine u.pushes h hx (fun _ e => e) hb d ?_
  intro a ha
  rw [trace_self (countable_parts (t.domain ha)).2]
  exact s ha

theorem both (h : pair X A ∈ g) (l : pair X B ∈ g) : pair X (A ∩ B) ∈ g := by
  obtain ⟨p,hp,k,w⟩ := u.gen.directed _ h _ l
  obtain ⟨Y,_,C,rfl,_⟩ := unpack u.model.1 (u.gen.cond _ hp)
  obtain ⟨hx,a⟩ := u.parts h
  obtain ⟨_,b⟩ := u.parts l
  obtain ⟨s,q⟩ := (below u.model.1 (u.gen.cond _ hp) (u.gen.cond _ h)).mp k
  have r := ((below u.model.1 (u.gen.cond _ hp) (u.gen.cond _ l)).mp w).2
  exact u.pushes hp hx s (u.model.1.intersection a.member b.member)
    (fun _ e => a.domain (mem_inter.mp e).1) (fun _ e => mem_inter.mpr ⟨q _ e,r _ e⟩)

theorem frequently (h : pair X A ∈ g) (l : pair X B ∈ g) : ∃ x ∈ A, x ∈ B := by
  obtain ⟨hx,w⟩ := u.parts (u.both h l)
  obtain ⟨x,t⟩ := w.exists u.model (low hx)
  exact ⟨x,mem_inter.mp t⟩

end Run
end
end UniversalDet.Foundations.Tower
