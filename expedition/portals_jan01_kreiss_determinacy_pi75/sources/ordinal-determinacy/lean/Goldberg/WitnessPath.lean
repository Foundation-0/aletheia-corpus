import Goldberg.HCDefinable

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

def PathTo (x S : Z) := ∀ y ∈ S, y = x ∨ ∃ z ∈ y, z ∈ S

def RootedIn (U M I H : Z) :=
  ∀ x ∈ M, ∃ S ∈ U, (I ∈ S ∨ H ∈ S) ∧ PathTo x S

theorem PathTo.reaches (t : PathTo x S) (r : M.IsTransitive)
    (a : y ∈ S) (b : y ∈ M) : x ∈ M := by
  induction y using ZFSet.mem_wf.induction with
  | h y ih =>
    rcases t _ a with e | ⟨_,u,v⟩
    · exact e ▸ b
    exact ih _ u v (r _ b u)

theorem RootedIn.bare (t : RootedIn U M I H) : Bare M I H := by
  intro B r i h x j
  obtain ⟨_,_,u,v⟩ := t x j
  exact u.elim (fun a => v.reaches r a i) (fun a => v.reaches r a h)

theorem depth_path (u : TableHome U) (r : U.IsTransitive) (i : y ∈ U)
    (h : depthAt n y x) : ∃ S ∈ U, y ∈ S ∧ PathTo x S := by
  induction n generalizing y with
  | zero =>
    change x = y at h
    refine ⟨_,u.extend _ i _ u.empty,mem_insert _ _,?_⟩
    intro z j
    exact .inl ((mem_singleton.mp j).trans h.symm)
  | succ n ih =>
    obtain ⟨z,a,b⟩ := h
    obtain ⟨S,j,k,t⟩ := ih (r _ i a) b
    refine ⟨_,u.extend _ i _ j,mem_insert _ _,?_⟩
    intro w l
    rcases mem_insert_iff.mp l with rfl|h
    · exact .inr ⟨_,a,mem_insert_of_mem _ k⟩
    exact (t _ h).imp_right fun ⟨_,e,f⟩ => ⟨_,e,mem_insert_of_mem _ f⟩

theorem Bare.rooted_in (b : Bare M I H) (t : TableHome U) (r : U.IsTransitive)
    (a : M ∈ U) (s : M.IsTransitive) (i : I ∈ M) (k : H ∈ M) : RootedIn U M I H := by
  intro x e
  obtain ⟨_,p|p⟩ := b.depth s i k e
  · obtain ⟨_,y,g,j⟩ := depth_path t r (r _ a i) p
    exact ⟨_,y,.inl g,j⟩
  obtain ⟨_,y,g,j⟩ := depth_path t r (r _ a k) p
  exact ⟨_,y,.inr g,j⟩

theorem rooted_code (i j k : α) :
    Expressible (fun W v => RootedIn W (v i) (v j) (v k)) := by
  unfold RootedIn PathTo
  firstOrder

end
end VerificationMaster.Goldberg
