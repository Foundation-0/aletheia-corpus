import Goldberg.ReturnLevels

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

theorem Passage.inject (ps : Passage M N f) (a : x ∈ M) (b : y ∈ M)
    (e : f x = f y) : x = y :=
  (ps.transfer (d' := ![x,y]) (Expressible.eq 0 1)
    (by intro j; fin_cases j; exact a; exact b)).mpr e

theorem Passage.short_book (ps : Passage M N f)
    (a : X ∈ M) (i : I ∈ M) (b : H ∈ M) (h : Ledger N (f X) (f I) (f H)) :
    Over M X I H N (f X) (f I) (f H) f := by
  have u : UniqueValues H := by
    intro x y z k l
    have e := ps.elem.entry ps.source ps.target b k
    have d := ps.elem.entry ps.source ps.target b l
    exact ps.inject (snd_in ps.source (ps.source _ b k)) (snd_in ps.source (ps.source _ b l))
      (h.unique e d)
  refine ⟨ps,⟨ps.source,a,i,b,(ps.ordinal i).mpr h.ord,u,?_⟩,rfl,rfl,rfl⟩
  intro j t
  have q : Expressible (fun W (v : Fin 2 → Z) => ∃ z ∈ W, pair (v 0) z ∈ v 1) := by
    firstOrder
  have y := ps.source _ i t
  have e := (ps.elem.mem y i).mp t
  obtain ⟨z,_,k⟩ := (ps.transfer (d' := ![j,H]) q
    (by intro r; fin_cases r; exact y; exact b)).mpr ⟨_,h.old e,h.lines _ e⟩
  exact (ev_eq u (show pair j z ∈ H from k)).symm ▸ (show pair j z ∈ H from k)

theorem Over.graph_down (v : Over M X I H N Y J G f)
    (g : G = graphOn J (ev G)) : H = graphOn I (ev H) := by
  have s := v.ledger
  have q : Expressible (fun W (v : Fin 2 → Z) =>
      ∀ p ∈ v 0, ∃ i ∈ v 1, ∃ x ∈ W, p = pair i x) := by firstOrder
  have k := v.passage.transfer (d' := ![H,I]) q
    (by intro j; fin_cases j; exact s.book; exact s.time)
  have u : ∀ p ∈ H, ∃ i ∈ I, ∃ x ∈ M, p = pair i x := by
    apply k.mpr
    change ∀ p ∈ f H, ∃ i ∈ f I, ∃ x ∈ N, p = pair i x
    rw [v.time,v.book]
    intro p h
    obtain ⟨i,l,rfl⟩ := mem_graphOn.mp (g ▸ h)
    exact ⟨_,l,_,snd_in v.passage.target
      (v.passage.target _ (v.book ▸ v.passage.elem.maps s.book) h),rfl⟩
  ext p
  constructor
  · intro a
    obtain ⟨_,j,_,_,rfl⟩ := u _ a
    exact pair_graphOn.mpr ⟨j,(ev_eq s.unique a).symm⟩
  intro a
  obtain ⟨_,j,rfl⟩ := mem_graphOn.mp a
  exact s.lines _ j

end
end VerificationMaster.Goldberg
