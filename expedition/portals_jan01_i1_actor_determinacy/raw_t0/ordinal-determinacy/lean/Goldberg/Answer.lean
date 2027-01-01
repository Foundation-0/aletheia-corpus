import Goldberg.Bounded

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l : Z}

def Answer (D H n z x y F : Z) :=
  Lip D F ∧ Locked D n F ∧ ∀ u ∈ Cantor D,
    Prefix (ev F u) z n ∧ (Prefix u z n →
      ¬ Earlier n (ev H (pair y (ev F u))) (ev H (pair x u)))

theorem reply (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (h : Assign D A K H)
    (s : n ∈ omegaZ) (t : z ∈ Cantor D) (b : x ∈ A) (c : y ∈ A)
    (r : valueAt D A K H n z x = valueAt D A K H n z y) :
    ∃ F ∈ D, Answer D H n z x y F := by
  have g := desk_old m d a h.1 s t
  have u : valueAt D A K H n z x ⊆ valueAt D A K H n z y := by rw [r]
  obtain ⟨F,o,p,v⟩ := (game_le m dc ad a g (rating m dc d k h s t) b c).mp u
  obtain ⟨G,q,w,l,f⟩ := constrain_ok m s t o p
  refine ⟨_,q,w,l,?_⟩
  intro j i
  refine ⟨(f _ i).2,?_⟩
  intro e t'
  have z' := v j i
  rw [pay_at c (value p.1 i),pay_at b i,plug_identity e] at z'
  apply z'
  have y' := h.2 _ c _ (value w.1 i)
  have eq : ev G j = plug n z (ev F j) := by rw [(f _ i).1,constrain,plug_identity e]
  rw [← eq]
  exact (lex_lt m dc d k s y' (h.2 _ b _ i)).mpr t'

theorem reply_at (m : ModelsZF D) (dc : DC D) (ad : AD D)
    (d : K ∈ D) (k : K.IsOrdinal) (a : A ∈ D) (h : Assign D A K H)
    (s : Dense D S) (l : n ∈ omegaZ) (b : x ∈ A) (c : y ∈ A)
    (v : width D i = n) (p : Prefix z (viewAt D S i) n)
    (r : mark D A K S H i x = mark D A K S H i y) :
    ∃ F ∈ D, Answer D H n z x y F := by
  unfold mark at r
  rw [v] at r
  obtain ⟨F,f,g,u,e⟩ := reply m dc ad d k a h l (view_real s i) b c r
  refine ⟨_,f,g,u,?_⟩
  intro j w
  exact ⟨fun _ r' => ((e _ w).1 _ r').trans (p _ r').symm,
    fun q => (e _ w).2 (fun _ r' => (q _ r').trans (p _ r'))⟩

end
end VerificationMaster.Goldberg
