import Foundations.Correspondence

/-! The image of a generic meets every ground dense set and consists
of pairwise compatible conditions. It suffices to test these properties
on the internal enumeration, even when the order is nonseparative. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Forcing Search.Code Search.Code.Collapse
variable {M P Q F L U V G D p q : Z} {w v : List Bool}

theorem different_bits (hp : p ∈ P) {b c : Bool}
    (h : p ∈ child P F U b) (k : p ∈ child P F U c) : b = c := by
  cases b <;> cases c
  · rfl
  · exact ((no.mp h).2 ⟨p,hp,(yes.mp k).2,fun _ z => z⟩).elim
  · exact ((no.mp k).2 ⟨p,hp,(yes.mp h).2,fun _ z => z⟩).elim
  · rfl

theorem overlap_words (hp : p ∈ P) (h : p ∈ walk P F U w) (k : p ∈ walk P F U v)
    (Q L V : Z) :
    ∃ r, walk Q L V r ⊆ walk Q L V w ∧ walk Q L V r ⊆ walk Q L V v := by
  induction w generalizing U V v with
  | nil => exact ⟨v,shrink _ _ _ _,fun _ e => e⟩
  | cons a w ih =>
    cases v with
    | nil => exact ⟨a :: w,fun _ e => e,shrink _ _ _ _⟩
    | cons b v =>
      have eq := different_bits hp (shrink P F (child P F U a) w h)
        (shrink P F (child P F U b) v k)
      subst b
      obtain ⟨r,x,y⟩ := ih h k (child Q L V a)
      exact ⟨a :: r,x,y⟩

def requests (P D T : Z) := P.sep fun p => ∃ q ∈ D, pair q p ∈ T

theorem requests_mem {T : Z} (m : ModelsZF M) (hp : P ∈ M) (hd : D ∈ M) (h : T ∈ M) :
    requests P D T ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ q ∈ v (some 0), pair q (v none) ∈ v (some 1)) := by firstOrder
  exact c.sep m hp ![D,T] (by intro i; fin_cases i; exact hd; exact h)

namespace Listing
variable (a : Listing M P F) (b : Listing M Q L)
include a

theorem overlap (gen : RevGen M P G) (h : Hits G (node P F w)) (k : Hits G (node P F v))
    (Q L : Z) : ∃ r, node Q L r ⊆ node Q L w ∧ node Q L r ⊆ node Q L v := by
  obtain ⟨p,hp,u⟩ := h
  obtain ⟨q,hq,z⟩ := k
  obtain ⟨x,hx,l,r⟩ := together gen hp hq
  have y := gen.cond _ hx
  exact overlap_words y ((a.atNode w).lower _ u _ y l) ((a.atNode v).lower _ z _ y r) Q L Q

theorem imposed_hit (gen : RevGen M P G) (h : Hits G (node P F w))
    (i : Imposes P (node P F w) p) (hp : p ∈ P) : p ∈ G := by
  obtain ⟨u,hu,k⟩ := h
  let E := P.sep (below p)
  have he : E ∈ M := by
    have c : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      below (v (some 0)) (v none)) := by unfold below; firstOrder
    exact c.sep a.model a.carrier (fun _ => p) (fun _ => a.model.trans _ a.carrier hp)
  have hit : ∃ r ∈ G, r ∈ E := by
    apply revMeet a.model a.carrier gen he sep_subset
    intro x hx
    obtain ⟨z,hz,l,r⟩ := together gen hx hu
    obtain ⟨s,hs,f,g⟩ := imposed i ((a.atNode w).lower _ k _ (gen.cond _ hz) r)
    exact ⟨s,mem_sep.mpr ⟨hs,fun _ e => f e⟩,fun _ e => g (l e)⟩
  obtain ⟨r,hr,e⟩ := hit
  exact up gen hr hp (fun _ z => (mem_sep.mp e).2 _ z)

theorem locate (gen : RevGen M P G) (h : p ∈ G) :
    ∃ w, Hits G (node P F w) ∧ Imposes P (node P F w) p := by
  have hp := gen.cond _ h
  have he := requests_mem a.model a.carrier (a.model.sing (a.model.trans _ a.carrier hp))
    (a.transfers_mem a)
  have hits : ∃ q ∈ G, q ∈ requests P {p} (transfers M P P F F) := by
    apply revMeet a.model a.carrier gen he sep_subset
    intro r hr
    obtain ⟨y,hy,l,k⟩ := together gen hr h
    obtain ⟨v,d⟩ := a.refine_node [] (show y ∈ node P F [] from gen.cond _ hy)
    obtain ⟨x,hx⟩ := (a.atNode ([] ++ v)).inhabited
    obtain ⟨u,hu,uy,ux⟩ := imposed d hx
    have j := (a.atNode _).lower _ hx _ hu ux
    have force : Imposes P (node P F ([] ++ v)) p := by
      intro z hz bad
      exact d _ hz (conflict_iff.mpr (((conflict_iff.mp bad).symm.refine k).symm))
    exact ⟨u,mem_sep.mpr ⟨hu,p,mem_singleton.mpr rfl,
      (a.transfers_iff a).mpr ⟨hp,_,j,force⟩⟩,fun _ e => uy (l e)⟩
  obtain ⟨q,hq,k⟩ := hits
  obtain ⟨x,hx,t⟩ := (mem_sep.mp k).2
  obtain rfl := mem_singleton.mp hx
  obtain ⟨_,w,u,i⟩ := (a.transfers_iff a).mp t
  exact ⟨w,⟨q,hq,u⟩,i⟩

include b

theorem consistent (gen : RevGen M P G) (hp : p ∈ transport M P Q F L G)
    (hq : q ∈ transport M P Q F L G) : ¬ Apart Q p q := by
  obtain ⟨_,w,h,i⟩ := (a.pushed b).mp hp
  obtain ⟨_,v,k,j⟩ := (a.pushed b).mp hq
  obtain ⟨r,x,y⟩ := a.overlap gen h k Q L
  obtain ⟨z,hz⟩ := (b.atNode r).inhabited
  obtain ⟨u,hu,l,g⟩ := imposed i (x hz)
  obtain ⟨t,ht,s,f⟩ := imposed j ((b.atNode v).lower _ (y hz) _ hu g)
  exact fun no => no ⟨t,ht,fun _ e => f (l e),s⟩

theorem transport_meet (gen : RevGen M P G) (hd : D ∈ M) (sub : D ⊆ Q)
    (dense : ∀ q ∈ Q, ∃ r ∈ D, q ⊆ r) : Hits (transport M P Q F L G) D := by
  have he := requests_mem a.model a.carrier hd (a.transfers_mem b)
  have hits : ∃ p ∈ G, p ∈ requests P D (transfers M P Q F L) := by
    apply revMeet a.model a.carrier gen he sep_subset
    intro p hp
    obtain ⟨w,i⟩ := a.refine_node [] (show p ∈ node P F [] from gen.cond _ hp)
    obtain ⟨q,hq⟩ := (b.atNode ([] ++ w)).inhabited
    obtain ⟨r,hr,l⟩ := dense q ((b.atNode _).sub hq)
    have rj := (b.atNode _).lower _ hq _ (sub hr) l
    obtain ⟨v,k⟩ := b.refine_node _ rj
    obtain ⟨x,hx⟩ := (a.atNode (([] ++ w) ++ v)).inhabited
    obtain ⟨y,hy,u,j⟩ := imposed i (nested _ _ _ _ hx)
    have t := (a.atNode _).lower _ hx _ hy j
    exact ⟨y,mem_sep.mpr ⟨hy,r,hr,(a.transfers_iff b).mpr ⟨sub hr,_,t,k⟩⟩,u⟩
  obtain ⟨p,hp,k⟩ := hits
  obtain ⟨q,hq,t⟩ := (mem_sep.mp k).2
  obtain ⟨_,w,i,j⟩ := (a.transfers_iff b).mp t
  exact ⟨q,(a.pushed b).mpr ⟨sub hq,w,⟨p,hp,i⟩,j⟩,hq⟩

end Listing
end
end UniversalDet.Foundations
