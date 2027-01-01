import Goldberg.Saturation

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

def Twins (I R x y : Z) :=
  ∀ z ∈ I, pair x z ∈ R ↔ pair y z ∈ R

structure Realizes (D A I R : Z) : Prop where
  result : interpreted D I R
  diagrams : Diagrams D A
  together : ∀ {α : Type} [Fintype α] {f : α → Z}, InModel I f →
    ∃ p ∈ A, InModel (region p) f ∧ occurs I R p

theorem Assembled.realizes (u : Assembled D J K A I R) (m : ModelsZF D) (d : Diagrams D A) :
    Realizes D A I R := ⟨u.interpreted m,d,fun b => u.contains b⟩

namespace Realizes
variable (re : Realizes D A I R)
include re

theorem three (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) :
    ∃ p ∈ A, occurs I R p ∧ x ∈ region p ∧ y ∈ region p ∧ z ∈ region p := by
  obtain ⟨_,v,h,t⟩ := re.together (f := ![x,y,z]) (by intro i; fin_cases i; exact a; exact b; exact c)
  exact ⟨_,v,t,h 0,h 1,h 2⟩

theorem twin_iff (a : p ∈ A) (s : occurs I R p)
    (h : x ∈ region p) (k : y ∈ region p) :
    Twins I R x y ↔ location D p x = location D p y := by
  constructor
  · intro w
    have t := re.diagrams.sound _ a
    apply ZFSet.ext
    intro z
    unfold location
    rw [t.1.members _ h,t.1.members _ k]
    apply exists_congr
    intro u
    apply and_congr_right
    intro i
    rw [← s.2 _ h _ i,← s.2 _ k _ i,w _ (s.1 i)]
  intro e z j
  obtain ⟨q,b,t,u,v,l⟩ := re.three (s.1 h) (s.1 k) j
  have w := (re.diagrams.equal a b s t h u k v).mp e
  have g := re.diagrams.sound _ b
  rw [t.2 _ u _ l,t.2 _ v _ l,g.2 _ u _ l,g.2 _ v _ l,w]

theorem incoming (a : x ∈ I) (b : y ∈ I) (c : z ∈ I) (u : Twins I R x y) :
    pair z x ∈ R ↔ pair z y ∈ R := by
  obtain ⟨p,e,s,h,k,l⟩ := re.three a b c
  have d := re.diagrams.sound _ e
  rw [s.2 _ l _ h,s.2 _ l _ k,d.2 _ l _ h,d.2 _ l _ k,(re.twin_iff e s h k).mp u]

end Realizes

end
end VerificationMaster.Goldberg
