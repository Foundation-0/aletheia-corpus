import Foundations.ResidualCut

/-! A ground set of open tower requests that the simultaneous
master will meet. A club sample contributes all its own requests. -/
namespace UniversalDet.Foundations.Residual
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
variable {τ σ ν u v : Z}
open Double
variable {s : Z}

def pool (M : Z) (κ : Ord) (F S : Z) :=
  (Subtower.opens M κ).sep fun D => ∀ X ∈ S, ∃ z ∈ S, Tower.Link F D X z

structure Selector (M : Z) (κ : Ord) (F : Z) : Prop where
  member : F ∈ M
  supply : ∀ D ∈ Subtower.opens M κ, ∀ X ∈ rankIn M κ, ∃ z ∈ rankIn M κ, Tower.Link F D X z
  useful : ∀ S, Simultaneous.Cut M κ S → ∀ D ∈ pool M κ F S, Simultaneous.Useful M S D

theorem selector (d : Ground M κ) : ∃ F, Selector M κ F := by
  let E := Subtower.opens M κ
  let K := rankIn M κ
  have m := d.model
  have he := Subtower.opens_mem m.1 d.card.2.1.1
  have k := Magidor.cut m.1 d.card
  have h : InModel M ![E,K,omegaZ,∅] := by
    intro i; fin_cases i; exact he; exact d.cap; exact m.1.omega_mem; exact m.1.empty
  obtain ⟨F,hf,q⟩ := binary m (m.1.un he d.cap) d.cap Simultaneous.select_code h (by
    intro D _ X _
    by_cases t : D ∈ E ∧ X ∈ K
    · obtain ⟨L,l,B,b,C,c,r⟩ := Simultaneous.localize m d.card d.unb t.1 t.2
      have u := m.1.power _ (Preserve.low l)
      exact ⟨_,k.ordered l (k.ordered b c),fun _ _ =>
        ⟨_,l,_,b,_,c,_,u,_,Preserve.low (k.ordered b c),rfl,rfl,
          (Simultaneous.setup_iff m.1 u (Preserve.low b) (Preserve.low c)).mpr ⟨rfl,r⟩⟩⟩
    exact ⟨_,k.empty,fun a b => (t ⟨a,b⟩).elim⟩)
  obtain ⟨f,j⟩ := book_iff.mp hf
  refine ⟨_,f,?_,?_⟩
  · intro D a X b
    obtain ⟨_,u,_⟩ := j.2 _ (pair_mem_prod.mpr ⟨mem_union.mpr (.inl a),mem_union.mpr (.inr b)⟩)
    exact ⟨_,(pair_mem_prod.mp (j.1 u)).2,u⟩
  intro S cut D a X b
  have t := cut.2.1
  have e := (mem_sep.mp a).1
  have x := k.trans _ cut.1 b
  obtain ⟨z,w,o⟩ := (mem_sep.mp a).2 _ b
  obtain ⟨L,_,B,b,C,c,U,u,y,_,rfl,rfl,v⟩ :=
    q _ (mem_union.mpr (.inl e)) _ (mem_union.mpr (.inr x)) _ o e x
  exact ⟨_,fst_in t w,_,fst_in t (snd_in t w),_,snd_in t (snd_in t w),
    ((Simultaneous.setup_iff m.1 u (Preserve.low b) (Preserve.low c)).mp v).2⟩

theorem pool_mem (d : Ground M κ) (f : Selector M κ F) (hs : S ∈ M) : pool M κ F S ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∀ X ∈ v (some 0), ∃ z ∈ v (some 0), Tower.Link (v (some 1)) (v none) X z) := by
    apply Expressible.boundedAll
    apply Expressible.bounded
    apply Tower.link_code
  exact c.sep d.model.1 (Subtower.opens_mem d.model.1 d.card.2.1.1) ![S,F]
    (by intro j; fin_cases j; exact hs; exact f.member)

theorem pool_club (d : Ground M κ) (f : Selector M κ F) (v : ModelsZFC V) (i : M ⊆ V)
    (hu : U ∈ V) (s : rankIn M κ ⊆ U) :
    HoldsClub V U (fun a => ∀ D ∈ a, D ∈ Subtower.opens M κ → D ∈ pool M κ F (a ∩ rankIn M κ)) := by
  let T : Rule3 (Fin 3) := fun _ r x y z =>
    x ∈ r 0 → y ∈ r 1 → z ∈ r 1 ∧ Tower.Link (r 2) x y z
  have c : Described3 T := by
    intro β r x y z
    unfold T
    iterate 2 apply Expressible.impl (by firstOrder)
    apply Expressible.conj (by firstOrder)
    apply Tower.link_code
  have h : InModel V ![Subtower.opens M κ,rankIn M κ,F] := by
    intro j; fin_cases j
    exact i (Subtower.opens_mem d.model.1 d.card.2.1.1)
    exact i d.cap
    exact i f.member
  have t := answer_club v hu c h (by
    intro x hx y _
    by_cases l : x ∈ Subtower.opens M κ ∧ y ∈ rankIn M κ
    · obtain ⟨_,b,o⟩ := f.supply _ l.1 _ l.2
      exact ⟨_,s b,fun _ _ => ⟨b,o⟩⟩
    exact ⟨_,hx,fun a b => (l ⟨a,b⟩).elim⟩)
  apply t.mono
  intro a _ r D x y
  refine mem_sep.mpr ⟨y,?_⟩
  intro X k
  obtain ⟨_,b,u⟩ := r _ x _ (mem_inter.mp k).1
  obtain ⟨z,o⟩ := u y (mem_inter.mp k).2
  exact ⟨_,mem_inter.mpr ⟨b,z⟩,o⟩

end
end UniversalDet.Foundations.Residual
