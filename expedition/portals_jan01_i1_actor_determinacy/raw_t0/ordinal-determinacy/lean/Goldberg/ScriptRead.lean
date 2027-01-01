import Goldberg.ScriptUnique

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

theorem script_read (m : ModelsZF D) (x : X ∈ D) (a : A ∈ D)
    (d : Proved D D X p (natZ n) A) (f : p ∈ omegaZ) :
    ∃ ψ : Form (Fin n), p = natZ (serial ψ Fin.val n) ∧ Truth D X ∅ ψ Fin.val n A := by
  obtain ⟨H,_,g,i,l,e⟩ := d
  induction i using ZFSet.mem_wf.induction generalizing n A p with
  | h i ih =>
    have prev {k : ℕ} {B q : Z} (t : q ∈ omegaZ) (b : B ∈ D) (z : prior H i q (natZ k) B) :
        ∃ ψ : Form (Fin k), q = natZ (serial ψ Fin.val k) ∧ Truth D X ∅ ψ Fin.val k B := by
      obtain ⟨_,j,u⟩ := z
      exact ih _ j b t (m.trans _ l j) u
    rcases g _ l _ f _ (natZ_mem m n) _ a e with c|⟨_,w,rfl,_,b,s,t⟩|
        ⟨_,w,_,v,rfl,_,b,_,c,s,y,t⟩|⟨_,w,rfl,_,_,k,_,b,s,t⟩
    · rcases c with ⟨_,j,_,k,d⟩|⟨_,j,rfl,t⟩
      · obtain ⟨u,h,rfl⟩ := natZ_cases j
        obtain ⟨v,r,rfl⟩ := natZ_cases k
        let i : Fin n := ⟨u,h⟩
        let j : Fin n := ⟨v,r⟩
        rcases d with ⟨rfl,t⟩|⟨rfl,t⟩
        · exact ⟨.eq i j,opcode_token m _ _ _,meaning m a t fun _ _ l _ z => atom_iff l z i j Eq⟩
        exact ⟨.mem i j,opcode_token m _ _ _,meaning m a t fun _ _ l _ z => atom_iff l z i j (· ∈ ·)⟩
      obtain ⟨u,r,rfl⟩ := natZ_cases j
      exact ⟨_,opcode_zero m _ _,tag_truth (f := Fin.val) m a (⟨u,r⟩ : Fin n) t⟩
    · obtain ⟨_,rfl,v⟩ := prev w b s
      exact ⟨_,opcode_zero m _ _,negation m a v t⟩
    · obtain ⟨_,rfl,h⟩ := prev w b s
      obtain ⟨_,rfl,k⟩ := prev v c y
      exact ⟨_,opcode_token m _ _ _,conjunction m a h k t⟩
    obtain rfl := (succ_iff n _).mp k
    obtain ⟨ψ,rfl,r⟩ := prev w b s
    exact ⟨_,by rw [serial,serial_last,opcode_zero m],binder m x a b (last_truth r) t⟩

theorem script_sound (m : ModelsZF D) (x : X ∈ D) (a : A ∈ D)
    (ψ : Form (Fin n)) (d : Proved D D X (natZ (serial ψ Fin.val n)) (natZ n) A) :
    Truth D X ∅ ψ Fin.val n A := by
  obtain ⟨θ,e,h⟩ := script_read m x a d (natZ_in_omega _)
  rwa [serial_injective _ _ _ Fin.val_injective (fun i => i.isLt) (natZ_inj.mp e)]
end
end VerificationMaster.Goldberg
