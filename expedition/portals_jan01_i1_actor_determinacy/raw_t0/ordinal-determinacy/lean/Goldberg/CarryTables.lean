import Goldberg.TableSteps

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}
open Foundations Construct OrdinalDefinition
variable {n : ℕ} {P₀ : Z → Prop}

def Carry (M N X : Z) := ∀ n : ℕ, ∀ A ∈ M, ∀ P : Z → Prop,
  Table M (natZ n) X A P → A ∈ N ∧ Table N (natZ n) X A P

theorem carry_down (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D) :
    Carry D (hereditary D) X :=
  fun _ _ b _ q => ⟨hc_of_table m dc a b q,table_down m q⟩

theorem carry_up (m : ModelsZF D) (dc : DC D) (a : X ∈ hereditary D) :
    Carry (hereditary D) D X :=
  fun _ _ b _ q => ⟨hc_old m b,table_up m dc a b q⟩

theorem Carry.derive (c : Carry M N X) (t : M.IsTransitive) (h : TableHome M) (v : TableHome N)
    (a : A ∈ M) (d : Derived M X F (natZ n) A) :
    A ∈ N ∧ Derived N X F (natZ n) A := by
  obtain ⟨H,_,g,i,l,r⟩ := d
  induction i using ZFSet.mem_wf.induction generalizing n A with
  | h i ih =>
    have prev {k : ℕ} {B : Z} (b : B ∈ M) (p : Prev H i (natZ k) B) :
        B ∈ N ∧ Derived N X F (natZ k) B := by
      obtain ⟨_,j,u⟩ := p
      exact ih _ j b (t _ l j) u
    rcases g _ l _ (h.numbers n) _ a r with f|⟨B,b,q,w⟩|⟨B,b,C,z,p,q,w⟩|⟨k,_,j,B,b,q,w⟩
    · rcases f with ⟨j,u,k,y,w|w⟩|⟨j,u,w⟩
      · obtain ⟨e,m⟩ := c _ _ a _ w
        exact ⟨e,v.atomic e (.inl ⟨_,u,_,y,.inl m⟩)⟩
      · obtain ⟨e,m⟩ := c _ _ a _ w
        exact ⟨e,v.atomic e (.inl ⟨_,u,_,y,.inr m⟩)⟩
      obtain ⟨e,m⟩ := c _ _ a _ w
      exact ⟨e,v.atomic e (.inr ⟨_,u,m⟩)⟩
    · obtain ⟨e,m⟩ := c _ _ a _ w
      obtain ⟨k,u⟩ := prev b q
      exact ⟨e,v.combine e u u fun _ _ x _ => .inr (.inl ⟨_,k,x,m⟩)⟩
    · obtain ⟨e,m⟩ := c _ _ a _ w
      obtain ⟨k,u⟩ := prev b p
      obtain ⟨i,r⟩ := prev z q
      exact ⟨e,v.combine e u r fun _ _ x y => .inr (.inr (.inl ⟨_,k,_,i,x,y,m⟩))⟩
    obtain rfl := (succ_iff n k).mp j
    obtain ⟨e,m⟩ := c _ _ a _ w
    obtain ⟨k,u⟩ := prev b q
    exact ⟨e,v.combine e u u fun _ _ x _ => .inr (.inr (.inr
      ⟨_,v.numbers (n+1),j,_,k,x,m⟩))⟩

end
end VerificationMaster.Goldberg
