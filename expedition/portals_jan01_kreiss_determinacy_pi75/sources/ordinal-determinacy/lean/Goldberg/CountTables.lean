import Goldberg.HullTable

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

theorem hull_derived (m : ModelsZF D) (h : Hull H Y) (r : Y ∈ D)
    (a : Support.arena D X ∅ ⊆ Y)
    (w : omegaZ ⊆ H) (x : X ∈ H)
    (b : B ∈ D) (l : Derived D X ∅ (natZ n) B) : B ∈ H := by
  obtain ⟨G,_,g,i,f,t⟩ := l
  induction i using ZFSet.mem_wf.induction generalizing n B with
  | h i ih =>
    have prev {k : ℕ} {A : Z} (e : A ∈ D) (p : Prev G i (natZ k) A) : A ∈ H := by
      obtain ⟨_,j,u⟩ := p
      exact ih _ j e (m.trans _ f j) u
    have d (j) (k : j ∈ natZ n) : j ∈ H :=
      w ((natural_bound m).ord.mem_trans k (natZ_in_omega n))
    rcases g _ f _ (natZ_mem m n) _ b t with u|⟨_,j,q,v⟩|⟨_,j,_,k,q,y,v⟩|⟨_,_,j,_,k,q,v⟩
    · rcases u with ⟨_,j,_,k,v|v⟩|⟨_,j,v⟩
      · exact hull_table m h r a w x (d _ j) (d _ k) b code_eq (fun _ _ => Iff.rfl) v
      · exact hull_table m h r a w x (d _ j) (d _ k) b code_mem (fun _ _ => Iff.rfl) v
      have z : (∅ : Z) ∈ H := w (by simpa [natZ] using natZ_in_omega 0)
      exact hull_table m h r a w x (d _ j) z b marker_code (fun _ _ => Iff.rfl) v
    · exact hull_table m h r a w x (prev j q) (prev j q) b code_neg (fun _ _ => Iff.rfl) v
    · exact hull_table m h r a w x (prev j q) (prev k y) b code_both (fun _ _ => Iff.rfl) v
    obtain rfl := (succ_iff n _).mp j
    exact hull_table m h r a w x (prev k q) (prev k q) b code_some (fun _ _ => Iff.rfl) v

theorem list_tables (m : ModelsZF D) (dc : DC D) (x : X ∈ D) :
    ∃ G ∈ D, ∀ n, ∀ B ∈ D, Derived D X ∅ (natZ n) B →
      ∃ i ∈ omegaZ, ev G i = B := by
  have u := Support.area m x m.empty
  obtain ⟨Y,r,_,v,_,_,⟨H,b,j,h⟩,q⟩ := Language.elementary_stage m dc u.internal
    (Prepare.both m dc (Prepare.naturals m) (Prepare.named m x))
  obtain ⟨w,e⟩ := q _ b j h
  obtain ⟨G,g,_,t⟩ := count_image b ⟨_,e⟩
  exact ⟨_,g,fun _ _ b l => t _ (hull_derived m h r v w e b l)⟩

end
end VerificationMaster.Goldberg
