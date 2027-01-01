import Goldberg.ReturnSubset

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

theorem Over.return_level (v : Over M X I H N Y J G f) (h : Chronicle N Y J G)
    (a : i ∈ I) (k : j ∈ i) (w : Construct.Definable (ev H j) ∅ B) :
    B ∈ ev H i := by
  have s := v.ledger
  have e := s.ord.mem_trans k a
  have r := (v.minute (s.display a)).mp a
  have t := (v.passage.elem.mem (s.display e) (s.display a)).mp k
  obtain ⟨n,ψ,u,l,d⟩ := defined_iff.mp w
  have p := s.old e
  have g := v.passage.embed_level p
  have q : InModel (f (ev H j)) (f ∘ u) := fun _ => g.maps (l _)
  let W := (f (ev H j)).sep fun x => Holds (f (ev H j)) ψ (bindVar x (f ∘ u))
  have z : definedBy (f (ev H j)) W ψ (f ∘ u) :=
    ⟨sep_subset,fun _ b => mem_sep.trans (and_iff_right b)⟩
  have y : W ∈ ev G (f i) :=
    (h.rule r).mpr (.inr ⟨_,t,by rw [←v.read e]; exact defined_iff.mpr ⟨_,ψ,_,q,z⟩⟩)
  obtain ⟨C,c,b⟩ := v.passage.subset_exists p ψ u l ⟨_,h.trans _ (h.old r) y,z⟩
  have eq := defined_unique d b
  subst C
  rw [v.test a c,defined_unique ((v.passage.defined p c l ψ).mp b) z]
  exact y

theorem Over.chronicle_down (v : Over M X I H N Y J G f) (h : Chronicle N Y J G) :
    Chronicle M X I H := by
  have s := v.ledger
  apply s.build
  intro i a x
  have r := (v.minute (s.display a)).mp a
  have u (b : x ∈ M) := v.passage.elem.mem b s.seed
  constructor
  · intro e
    have k := s.trans _ (s.old a) e
    rcases (h.rule r).mp ((v.test a k).mp e) with b|⟨_,t,w⟩
    · exact .inl ((u k).mpr (v.seed.symm ▸ b))
    exact .inr (v.recover_subset h a k t w)
  rintro (b|⟨_,k,w⟩)
  · have t := s.trans _ s.seed b
    exact (v.test a t).mpr ((h.rule r).mpr (.inl (v.seed ▸ (u t).mp b)))
  exact v.return_level h a k w

end
end VerificationMaster.Goldberg
