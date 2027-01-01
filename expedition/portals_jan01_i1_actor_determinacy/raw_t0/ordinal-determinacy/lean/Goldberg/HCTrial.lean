import Goldberg.HCMove

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

variable {E : Z → Z → Z → Prop}

def unpackMove (D F : Z) : Fin 7 → Z → Z :=
  ![fun x => arg D (tapeFields D x (false,false)),
    fun x => arg D (tapeFields D x (false,true)),
    fun x => arg D (tapeFields D x (true,false)),
    fun x => tapeFields D x (true,true),
    fun x => ev F (param D (tapeFields D x (false,false))),
    fun x => ev F (param D (tapeFields D x (false,true))),
    fun x => ev F (param D (tapeFields D x (true,false)))]

theorem unpack_input (m : ModelsZF D) (i : Fin 7) :
    InputAt D F A₀ (unpackMove D F i) := by
  have t := tapeFields_cont (A₀ := A₀) m
  fin_cases i
  · exact .inl ((t (false,false)).col_k m 1)
  · exact .inl ((t (false,true)).col_k m 1)
  · exact .inl ((t (true,false)).col_k m 1)
  · exact .inl (t (true,true))
  · exact .inr ⟨_,(t (false,false)).col_k m 2,fun _ => rfl⟩
  · exact .inr ⟨_,(t (false,true)).col_k m 2,fun _ => rfl⟩
  exact .inr ⟨_,(t (true,false)).col_k m 2,fun _ => rfl⟩

theorem hc_trial (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (t : Accessible D (hereditary D) F) (e : LocalRel D E) :
    Both D (trial D E (listing D F) (relationOf D F)) := by
  have h := hc_term m dc ad t (ht_body m dc e) (unpackMove D F) (top m) (unpack_input m)
  have w : DecideOn D (fun _ => True) (trial D E (listing D F) (relationOf D F)) := by
    apply h.iff
    intro x j _
    have r (i) := (listing_fn m t.covers.1).val
      (mem_powers.mp ((tapeFields_cont (A₀ := fun _ => True) m i).2.1 _ j trivial)).1
    let v := fun i => unpackMove D F i x
    have u : left (v 4) ∈ D := r (false,false)
    have y : left (v 5) ∈ D := r (false,true)
    change localBody D E v ↔ _
    rw [localBody,validList_iff m u,validList_iff m y]
    rfl
  exact ⟨Positive.iff w.1 fun _ _ => ⟨fun k => k.2,fun k => ⟨trivial,k⟩⟩,
    Positive.iff w.2 fun _ _ => ⟨fun k => k.2,fun k => ⟨trivial,k⟩⟩⟩

end
end VerificationMaster.Goldberg
