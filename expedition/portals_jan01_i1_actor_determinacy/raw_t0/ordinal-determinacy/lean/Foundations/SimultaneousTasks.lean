import Foundations.SimultaneousOrder

/-! The next slot can always be filled and served. The support
of any new capture is added to the set that must be preserved. -/
namespace UniversalDet.Foundations.Simultaneous
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Poveda

def saved (M D a X : Z) :=
  ∃ q ∈ D, Captures M a q ∧ ∃ Y ∈ X, ∃ A ∈ M, q = pair Y A

def served (M T S E p i : Z) :=
  ∃ a ∈ T, ∃ X ∈ S, ∃ F ∈ M, names M p a X F ∧
    ∃ D ∈ a, pair i D ∈ F ∧ (D ∈ E → saved M D a X)

def tasks (M T S E P : Z) := filterPairs (prod P slots) (served M T S E)

theorem tasks_mem (m : ModelsZF M) (ht : T ∈ M) (hs : S ∈ M) (he : E ∈ M) (hp : P ∈ M) :
    tasks M T S E P ∈ M := by
  let j := fun i : Fin 3 => some (some (some i))
  apply table_mem m (m.product hp (m.product m.omega_mem m.omega_mem)) ![T,S,E]
    (by intro i; fin_cases i; exact ht; exact hs; exact he) _
    (fun W v => served W (v (j 0)) (v (j 1)) (v (j 2)) (v (some none)) (v none))
  · unfold served names saved Captures Restricts
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

structure Plan (M : Z) (κ : Ord) (W S E T : Z) : Prop where
  stage : Stage M (rankIn M κ) W
  support : S ∈ M
  bounded : S ⊆ rankIn M κ
  family : E ∈ M
  subset : ∀ D ∈ E, D ⊆ space M κ
  stable : Stable M (rankIn M κ) W T
  regular : ∀ a ∈ T, Prepared M (rankIn M κ) W a ∧ Restrictable a ∧
    Supports (rankIn M κ) a ∧ Informed M S E a

variable (l : Plan M κ W S E T)
include l

theorem Plan.extend (ha : a ∈ T) (hx : X ∈ S) (xa : X ∈ a) (d : D ∈ a) :
    ∃ b ∈ T, ∃ Y ∈ S, Y ∈ b ∧ X ⊆ Y ∧ EndExtends X a b ∧ (D ∈ E → saved M D b Y) := by
  by_cases e : D ∈ E
  · obtain ⟨p,t,_,z⟩ := l.regular _ ha
    obtain ⟨L,u,y,B,_,C,_,h,i⟩ := z _ d e _ xa hx
    obtain ⟨b,hb,g,q,hd,v,r⟩ := advance l.stage ha l.stable p t h u (l.bounded y) i (l.subset _ e)
    obtain ⟨U,_,A,rfl,f⟩ := unpack l.stage.model.1 (l.subset _ e hd)
    exact ⟨_,hb,_,y,g.1 _ u,fun _ k => h.trans _ h.contains k,g,
      fun _ => ⟨_,hd,r,_,fst_in h.trans v,_,f.member,rfl⟩⟩
  exact ⟨_,ha,_,hx,xa,fun _ k => k,⟨fun _ k => k,fun _ _ _ _ k _ => k⟩,fun y => (e y).elim⟩

theorem Plan.next (hp : p ∈ positions M W S T) (hi : i ∈ slots) :
    ∃ q ∈ positions M W S T, relates (steps M T S (positions M W S T)) q p ∧
      served M T S E q i := by
  have m := l.stage.model.1
  obtain ⟨a,ha,X,hx,F,hf,rfl,xa,r⟩ := decode hp
  obtain ⟨J,hj,u,j,D,d,k⟩ := r.fill m l.stage.member (countable_parts (l.stable.domain ha)).2
    ⟨_,xa⟩ hf hi
  obtain ⟨b,hb,Y,hy,y,s,e,h⟩ := l.extend ha hx xa d
  obtain ⟨G,hg,w,z⟩ := u.grow m l.stage.member (l.stable.domain hb) (fun _ t => e.1 _ t) hj
  have q := encode m l.support hb hy y hg w
  exact ⟨_,q,follow m l.support hp q ha hb hx hy hf hg rfl rfl s (fun _ t => z (j t)) e,
    _,hb,_,hy,_,hg,⟨_,m.ordered (m.trans _ l.support hy) hg,rfl,rfl⟩,_,e.1 _ d,z k,h⟩

end
end UniversalDet.Foundations.Simultaneous
