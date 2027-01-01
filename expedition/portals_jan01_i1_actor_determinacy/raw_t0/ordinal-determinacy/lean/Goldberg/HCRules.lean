import Goldberg.HCFunctions

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

theorem ht_index (m : ModelsZF D) (n : ℕ) : natZ n ∈ hereditary D :=
  objects_trans m m.omega_mem _ (omega_object m) (natZ_in_omega n)

theorem ht_col [Fintype α] (m : ModelsZF D) (dc : DC D)
    (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) fun v => col D (f v) (g v) := by
  have w := omega_object m
  have e := hc_table m dc
  exact ht_sep (P := fun v i => num D (f v) i ∈ g v) m dc (Tm.const w)
    ((ht_ev m dc (Tm.const e) (ht_pair m dc (a.lift some) (Tm.var none))).mem (b.lift some))

theorem ht_copies (m : ModelsZF D) (dc : DC D) [Fintype α] (l j Q : α) :
    Boundary.Rel (hereditary D) (fun v =>
      markedCopies D (left (v l)) (right (v l)) (left (v j)) (v Q)) := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  have w := omega_object m
  have e := hc_table m dc
  have z := ht_index m 0
  have y := ht_index m 1
  have x := ht_index m 2
  unfold markedCopies num
  repeat' first | apply ht_all t | apply ht_col m dc | apply ht_ev m dc | apply ht_pair m dc | apply (ht_left m dc).use | apply (ht_right m dc).use | modelStep

theorem ht_preserves (m : ModelsZF D) (dc : DC D) (i j : α) :
    Boundary.Rel (hereditary D) (fun v =>
      Preserves (left (v i)) (right (v i)) (left (v j)) (right (v j))) := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  unfold Preserves
  repeat' first | apply ht_all t | apply ht_pair m dc | apply (ht_left m dc).use | apply (ht_right m dc).use | apply (ht_roster m dc).use | modelStep

end
end VerificationMaster.Goldberg
