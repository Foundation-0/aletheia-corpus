import Goldberg.RowTransfer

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


theorem Window.script (win : Window D U) (seed : X ∈ U)
    (a : A ∈ D) (d : Proved D D X p (natZ n) A) (f : p ∈ omegaZ) :
    A ∈ U ∧ Proved D U X p (natZ n) A := by
  have t := win.model.trans
  have h := home_zf win.model
  have v := win.home
  obtain ⟨H,_,g,i,l,e⟩ := d
  induction i using ZFSet.mem_wf.induction generalizing n A p with
  | h i ih =>
    have prev {k : ℕ} {B q : Z} (u : q ∈ omegaZ) (b : B ∈ D) (z : prior H i q (natZ k) B) :
        B ∈ U ∧ Proved D U X q (natZ k) B := by
      obtain ⟨_,j,r⟩ := z
      exact ih _ j b u (t _ l j) r
    obtain ⟨u,rfl⟩ := omegaZ_cases f
    rcases g _ l _ f _ (h.numbers n) _ a e with y|⟨_,w,o,_,b,s,r⟩|
        ⟨_,w,_,d,o,_,b,_,j,s,y,r⟩|⟨_,w,o,_,_,k,_,b,s,r⟩
    · rcases y with ⟨_,j,_,k,⟨q,w⟩|⟨q,w⟩⟩|⟨_,j,q,w⟩
      · obtain ⟨e,m⟩ := win.down0 seed (win.trans _ (v.numbers _) j) (win.trans _ (v.numbers _) k) a w
        exact ⟨e,v.beginScript e (.inl ⟨_,j,_,k,.inl ⟨q,m⟩⟩)⟩
      · obtain ⟨e,m⟩ := win.down1 seed (win.trans _ (v.numbers _) j) (win.trans _ (v.numbers _) k) a w
        exact ⟨e,v.beginScript e (.inl ⟨_,j,_,k,.inr ⟨q,m⟩⟩)⟩
      obtain ⟨e,m⟩ := win.down2 seed (win.trans _ (v.numbers _) j) v.empty a w
      exact ⟨e,v.beginScript e (.inr ⟨_,j,q,m⟩)⟩
    · obtain ⟨k,u⟩ := prev w b s
      obtain ⟨e,m⟩ := win.down3 seed k k a r
      exact ⟨e,v.mergeScripts e u u fun _ _ x _ => .inr (.inl ⟨_,w,o,_,k,x,m⟩)⟩
    · obtain ⟨k,u⟩ := prev w b s
      obtain ⟨i,h⟩ := prev d j y
      obtain ⟨e,m⟩ := win.down4 seed k i a r
      exact ⟨e,v.mergeScripts e u h fun _ _ x z => .inr (.inr (.inl ⟨_,w,_,d,o,_,k,_,i,x,z,m⟩))⟩
    obtain rfl := (succ_iff n _).mp k
    obtain ⟨i,z⟩ := prev w b s
    obtain ⟨e,m⟩ := win.down5 seed i i a r
    exact ⟨e,v.mergeScripts e z z fun _ _ x _ => .inr (.inr (.inr
      ⟨_,w,o,_,v.numbers (n+1),k,_,i,x,m⟩))⟩
end
end VerificationMaster.Goldberg
