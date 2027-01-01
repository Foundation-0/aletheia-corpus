import Foundations.PartialsHeights

/-! Reflect compatible extensions and dense refinements into the
sample by two binary choice functions. -/
namespace UniversalDet.Foundations.Partials
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion

def ExtendsAt (P H p G : Z) := G ∈ P ∧ (∀ z ∈ H, z ∈ G) ∧ p ∈ G
def Reaches (P a : Z) := ∀ H ∈ a, ∀ p ∈ a,
  (∃ G ∈ P, ExtendsAt P H p G) → ∃ G ∈ a, ExtendsAt P H p G
def Refines (P E a : Z) := ∀ H ∈ a, H ∈ P → ∀ D ∈ a, D ∈ E →
  ∃ G ∈ a, G ∈ P ∧ H ⊆ G ∧ G ∈ D

theorem reaches (v : ModelsZFC V) (hu : U ∈ V) (hp : P ∈ V) (s : P ⊆ U) :
    HoldsClub V U (Reaches P) := by
  let T : Rule3 (Fin 1) := fun _ r x y z =>
    (∃ G ∈ r 0, ExtendsAt (r 0) x y G) → ExtendsAt (r 0) x y z
  have c : Described3 T := by
    intro β r x y z
    unfold T ExtendsAt
    firstOrder
  have h : InModel V (fun _ : Fin 1 => P) := fun _ => hp
  have t := answer_club v hu c h (by
    intro x hx y _
    by_cases l : ∃ G ∈ P, ExtendsAt P x y G
    · obtain ⟨G,hG,k⟩ := l
      exact ⟨_,s hG,fun _ => k⟩
    exact ⟨_,hx,fun a => (l a).elim⟩)
  apply t.mono
  intro a _ r H x p y l
  obtain ⟨G,hG,q⟩ := r _ x _ y
  exact ⟨_,hG,q l⟩

theorem refines (v : ModelsZFC V) (hu : U ∈ V) (hp : P ∈ V) (s : P ⊆ U) :
    HoldsClub V U (Refines P (openSets V P (reverse P))) := by
  let E := openSets V P (reverse P)
  let T : Rule3 (Fin 2) := fun _ r x y z => x ∈ r 0 → y ∈ r 1 →
    z ∈ r 0 ∧ (∀ t ∈ x, t ∈ z) ∧ z ∈ y
  have c : Described3 T := by
    intro β r x y z
    unfold T
    firstOrder
  have h : InModel V ![P,E] := by
    intro j; fin_cases j; exact hp; exact openSets_in v.1 hp (reverse_order v.1 hp).order
  have t := answer_club v hu c h (by
    intro x hx y _
    by_cases l : x ∈ P ∧ y ∈ E
    · have b := (openSets_iff.mp l.2).2
      obtain ⟨G,hG,q⟩ := b.2.1 _ l.1
      exact ⟨_,s (b.1 _ hG),fun _ _ => ⟨b.1 _ hG,(reverse_mem.mp q).2.2,hG⟩⟩
    exact ⟨_,hx,fun a b => (l ⟨a,b⟩).elim⟩)
  apply t.mono
  intro a _ r H x i D y l
  obtain ⟨G,hG,q⟩ := r _ x _ y
  exact ⟨_,hG,q i l⟩

structure Prepared (M : Z) (κ : Ord) (g a : Z) (β : Ord) : Prop where
  small : β < κ
  big : Ordinal.omega0 < β
  limit : IsSuccLimit β
  contains : levy β ⊆ a
  short : ∀ H ∈ a, H ∈ body M κ g → ∃ α < β, LevyGeneric M α H
  extendsAt : Reaches (body M κ g) a
  refines : Refines (body M κ g) (requests M κ g) a

theorem prepared (w : Founded M κ g) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (hu : U ∈ extension M g)
    (s : rankIn M κ ⊆ U) (i : body M κ g ⊆ U) :
    HoldsClub (extension M g) U (fun a => ∃ β, Prepared M κ g a β) := by
  have v := w.forcing.zfc w.gen w.model.2
  have h := (base w).order.conditions
  have c := (cut w cnt unb hu s).and v hu ((heights w hu s).and v hu
    ((levels w hu s).and v hu ((reaches v hu h i).and v hu (refines v hu h i))))
  apply c.mono
  rintro a _ ⟨⟨d,β,l,b,r,e⟩,t,u,x,y⟩
  refine ⟨β,l,b,r,?_,?_,x,y⟩
  · intro p hp
    let γ := Order.succ p.rank
    have k : γ < β := r.succ_lt (condition_rank r b hp)
    have f : γ.toZFSet ∈ a ∩ κ.toZFSet := by rw [e]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr k
    have j := k.trans l
    exact d _ (u _ j (mem_inter.mp f).1) (small_levy w.model.1 w.card j)
      (restrict_rank hp (lt_succ _))
  intro H ha hm
  obtain ⟨α,k,hα,z⟩ := t _ ha hm
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mp ?_,z⟩
  rw [← e]
  exact mem_inter.mpr ⟨hα,Ordinal.toZFSet_mem_toZFSet_iff.mpr k⟩

end
end UniversalDet.Foundations.Partials
