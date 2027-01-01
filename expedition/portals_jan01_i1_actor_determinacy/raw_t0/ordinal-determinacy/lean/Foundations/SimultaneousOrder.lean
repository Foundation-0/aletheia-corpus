import Foundations.SimultaneousState

/-! Extend the table and the list of protected supports, and
preserve the old traces on those supports. -/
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

def names (M p a X F : Z) := ∃ y ∈ M, p = pair a y ∧ y = pair X F

theorem named (h : names M p a X F) : p = state a X F := by
  obtain ⟨y,_,e,rfl⟩ := h
  exact e

def follows (M T S p q : Z) :=
  ∃ a ∈ T, ∃ b ∈ T, ∃ X ∈ S, ∃ Y ∈ S, ∃ F ∈ M, ∃ G ∈ M,
    names M p a X F ∧ names M q b Y G ∧
      (∀ x ∈ X, x ∈ Y) ∧ (∀ t ∈ F, t ∈ G) ∧ EndExtends X a b

def steps (M T S P : Z) := filterPairs (prod P P) fun q p => follows M T S p q

theorem steps_mem (m : ModelsZF M) (ht : T ∈ M) (hs : S ∈ M) (hp : P ∈ M) :
    steps M T S P ∈ M := by
  let j := fun i : Fin 2 => some (some (some i))
  apply table_mem m (m.product hp hp) ![T,S] (by intro i; fin_cases i; exact ht; exact hs) _
    (fun W v => follows W (v (j 0)) (v (j 1)) (v none) (v (some none)))
  · unfold follows names EndExtends
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem follow (m : ModelsZF M) (hs : S ∈ M) (hp : p ∈ P) (hq : q ∈ P)
    (ha : a ∈ T) (hb : b ∈ T) (hx : X ∈ S) (hy : Y ∈ S) (hf : F ∈ M) (hg : G ∈ M)
    (u : p = state a X F) (v : q = state b Y G)
    (i : X ⊆ Y) (j : F ⊆ G) (e : EndExtends X a b) :
    relates (steps M T S P) q p :=
  pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hq,hp⟩,_,ha,_,hb,_,hx,_,hy,_,hf,_,hg,
    ⟨_,m.ordered (m.trans _ hs hx) hf,u,rfl⟩,⟨_,m.ordered (m.trans _ hs hy) hg,v,rfl⟩,
    fun _ l => i l,fun _ l => j l,e⟩

theorem read_step (h : relates (steps M T S P) (state b Y G) (state a X F)) :
    X ⊆ Y ∧ F ⊆ G ∧ EndExtends X a b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,u,v,i,j,e⟩ := pair_filterPairs.mp h
  obtain ⟨rfl,rfl,rfl⟩ := state_inj (named u)
  obtain ⟨rfl,rfl,rfl⟩ := state_inj (named v)
  exact ⟨fun _ l => i _ l,fun _ l => j _ l,e⟩

theorem order_base (m : ModelsZF M) (hw : W ∈ M) (hs : S ∈ M) (ht : T ∈ M) :
    Base M (positions M W S T) (steps M T S (positions M W S T)) := by
  have hp := positions_mem m hw hs ht
  refine ⟨m,hp,steps_mem m ht hs hp,by unfold steps filterPairs; exact sep_subset,?_,?_⟩
  · intro p h
    obtain ⟨a,ha,X,hx,F,hf,rfl,_⟩ := decode h
    exact follow m hs h h ha ha hx hx hf hf rfl rfl (fun _ y => y) (fun _ y => y)
      ⟨fun _ y => y,fun _ _ _ _ y _ => y⟩
  intro r q p l k
  obtain ⟨hr,hq⟩ := pair_mem_prod.mp (pair_filterPairs.mp l).1
  have u := (pair_mem_prod.mp (pair_filterPairs.mp k).1).2
  obtain ⟨a,ha,X,hx,F,hf,rfl,_⟩ := decode u
  obtain ⟨b,hb,Y,hy,G,hg,rfl,_⟩ := decode hq
  obtain ⟨c,hc,B,z,J,w,rfl,_⟩ := decode hr
  obtain ⟨i,j,e⟩ := read_step k
  obtain ⟨s,t,d⟩ := read_step l
  exact follow m hs u hr ha hc hx z hf w rfl rfl (fun _ y => s (i y)) (fun _ y => t (j y))
    (e.trans ⟨d.1,fun _ h q => d.2 _ h (i q)⟩)

end
end UniversalDet.Foundations.Simultaneous
