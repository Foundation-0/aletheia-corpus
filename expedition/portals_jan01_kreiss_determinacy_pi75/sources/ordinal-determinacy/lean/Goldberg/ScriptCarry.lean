import Goldberg.ScriptRead

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open Foundations Construct Support.Names
variable {M N O : Z} {α β γ : Type} {n : ℕ} {R₀ R₁ : Z → Prop}
variable {p₀ q₀ : (α → Z) → Prop} {φ : Form (Fin 2)}
open OrdinalDefinition
variable {U₀ : Operation}
variable {ι : Type} {i' j' r' k' s' : ℕ}

theorem Carry.script (c : Carry M N X) (t : M.IsTransitive) (h : TableHome M) (v : TableHome N)
    (a : A ∈ M) (d : Proved D M X p (natZ n) A) (f : p ∈ omegaZ) :
    A ∈ N ∧ Proved D N X p (natZ n) A := by
  obtain ⟨H,_,g,i,l,e⟩ := d
  induction i using ZFSet.mem_wf.induction generalizing n A p with
  | h i ih =>
    have prev {k : ℕ} {B q : Z} (u : q ∈ omegaZ) (b : B ∈ M) (z : prior H i q (natZ k) B) :
        B ∈ N ∧ Proved D N X q (natZ k) B := by
      obtain ⟨_,j,r⟩ := z
      exact ih _ j b u (t _ l j) r
    obtain ⟨u,rfl⟩ := omegaZ_cases f
    rcases g _ l _ f _ (h.numbers n) _ a e with y|⟨_,w,o,_,b,s,r⟩|
        ⟨_,w,_,d,o,_,b,_,j,s,y,r⟩|⟨_,w,o,_,_,k,_,b,s,r⟩
    · rcases y with ⟨_,j,_,k,⟨q,w⟩|⟨q,w⟩⟩|⟨_,j,q,w⟩
      · obtain ⟨e,m⟩ := c _ _ a _ w
        exact ⟨e,v.beginScript e (.inl ⟨_,j,_,k,.inl ⟨q,m⟩⟩)⟩
      · obtain ⟨e,m⟩ := c _ _ a _ w
        exact ⟨e,v.beginScript e (.inl ⟨_,j,_,k,.inr ⟨q,m⟩⟩)⟩
      obtain ⟨e,m⟩ := c _ _ a _ w
      exact ⟨e,v.beginScript e (.inr ⟨_,j,q,m⟩)⟩
    · obtain ⟨e,m⟩ := c _ _ a _ r
      obtain ⟨k,u⟩ := prev w b s
      exact ⟨e,v.mergeScripts e u u fun _ _ x _ => .inr (.inl ⟨_,w,o,_,k,x,m⟩)⟩
    · obtain ⟨e,m⟩ := c _ _ a _ r
      obtain ⟨k,u⟩ := prev w b s
      obtain ⟨i,h⟩ := prev d j y
      exact ⟨e,v.mergeScripts e u h fun _ _ x z => .inr (.inr (.inl ⟨_,w,_,d,o,_,k,_,i,x,z,m⟩))⟩
    obtain rfl := (succ_iff n _).mp k
    obtain ⟨e,m⟩ := c _ _ a _ r
    obtain ⟨i,z⟩ := prev w b s
    exact ⟨e,v.mergeScripts e z z fun _ _ x _ => .inr (.inr (.inr
      ⟨_,w,o,_,v.numbers (n+1),k,_,i,x,m⟩))⟩
end
end VerificationMaster.Goldberg
