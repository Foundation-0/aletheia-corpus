import Goldberg.Window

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


theorem Window.derive (win : Window D U) (seed : X ∈ U)
    (a : A ∈ D) (d : Derived D X ∅ (natZ n) A) :
    A ∈ U ∧ Derived U X ∅ (natZ n) A := by
  have t := win.model.trans
  have h := home_zf win.model
  have v := win.home
  obtain ⟨H,_,g,i,l,r⟩ := d
  induction i using ZFSet.mem_wf.induction generalizing n A with
  | h i ih =>
    have prev {k : ℕ} {B : Z} (b : B ∈ D) (p : Prev H i (natZ k) B) :
        B ∈ U ∧ Derived U X ∅ (natZ k) B := by
      obtain ⟨_,j,u⟩ := p
      exact ih _ j b (t _ l j) u
    rcases g _ l _ (h.numbers n) _ a r with f|⟨B,b,q,w⟩|⟨B,b,C,z,p,q,w⟩|⟨k,_,j,B,b,q,w⟩
    · rcases f with ⟨j,u,k,y,w|w⟩|⟨j,u,w⟩
      · obtain ⟨e,m⟩ := win.down0 seed (win.trans _ (v.numbers _) u) (win.trans _ (v.numbers _) y) a w
        exact ⟨e,v.atomic e (.inl ⟨_,u,_,y,.inl m⟩)⟩
      · obtain ⟨e,m⟩ := win.down1 seed (win.trans _ (v.numbers _) u) (win.trans _ (v.numbers _) y) a w
        exact ⟨e,v.atomic e (.inl ⟨_,u,_,y,.inr m⟩)⟩
      obtain ⟨e,m⟩ := win.down2 seed (win.trans _ (v.numbers _) u) v.empty a w
      exact ⟨e,v.atomic e (.inr ⟨_,u,m⟩)⟩
    · obtain ⟨k,u⟩ := prev b q
      obtain ⟨e,m⟩ := win.down3 seed k k a w
      exact ⟨e,v.combine e u u fun _ _ x _ => .inr (.inl ⟨_,k,x,m⟩)⟩
    · obtain ⟨k,u⟩ := prev b p
      obtain ⟨i,r⟩ := prev z q
      obtain ⟨e,m⟩ := win.down4 seed k i a w
      exact ⟨e,v.combine e u r fun _ _ x y => .inr (.inr (.inl ⟨_,k,_,i,x,y,m⟩))⟩
    obtain rfl := (succ_iff n k).mp j
    obtain ⟨k,u⟩ := prev b q
    obtain ⟨e,m⟩ := win.down5 seed k k a w
    exact ⟨e,v.combine e u u fun _ _ x _ => .inr (.inr (.inr
      ⟨_,v.numbers (n+1),j,_,k,x,m⟩))⟩

end
end VerificationMaster.Goldberg
