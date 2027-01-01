import Goldberg.HCSeparation

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {α β γ : Type} {M N O : Z} {f g h : (α → Z) → Z} {P : (α → Z) → Z → Prop}
variable {A₀ : Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary} {key : TruthKey}

theorem ht_ev [Fintype α] (m : ModelsZF D) (dc : DC D)
    (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) (fun v => ev (f v) (g v)) :=
  ht_union m dc (ht_sep (P := fun v x => pair (g v) x ∈ f v) m dc
    (ht_union m dc (ht_union m dc a))
    ((ht_pair m dc (b.lift some) (Tm.var none)).mem (a.lift some)))

theorem ht_left (m : ModelsZF D) (dc : DC D) : Fn (hereditary D) left := by
  have t := objects_trans m m.omega_mem
  unfold Fn left
  repeat' first | apply ht_ex t | apply ht_pair m dc | apply ht_union m dc | apply ht_sep m dc | modelStep

theorem ht_right (m : ModelsZF D) (dc : DC D) : Fn (hereditary D) right := by
  have t := objects_trans m m.omega_mem
  unfold Fn right
  repeat' first | apply ht_ex t | apply ht_pair m dc | apply ht_union m dc | apply ht_sep m dc | modelStep

theorem ht_product (m : ModelsZF D) (dc : DC D)
    (a : Tm (hereditary D) f) (b : Tm (hereditary D) g) :
    Tm (hereditary D) (fun v => prod (f v) (g v)) := by
  have t := objects_trans m m.omega_mem
  apply ht_by_mem t (fun v h => hc_product m dc (a.closed _ h) (b.closed _ h))
  apply Boundary.Rel.iff_of (P := fun v : Option α → Z =>
    ∃ x ∈ f (v ∘ some), ∃ y ∈ g (v ∘ some), v none = pair x y)
  · apply ht_ex t (a.lift some)
    apply ht_ex t ((b.lift some).lift some)
    exact (Tm.var (some (some none))).eq (ht_pair m dc (Tm.var (some none)) (Tm.var none))
  exact fun _ _ => mem_prod.symm

theorem ht_roster (m : ModelsZF D) (dc : DC D) : Fn (hereditary D) roster := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  have y : hereditary D ∈ D := objects_old m m.omega_mem
  have w := omega_object m
  apply ht_by_mem t
  · intro v h
    apply hc_closed m dc
    apply roster_count m (m.trans _ y (h ()))
    intro _ i
    obtain ⟨_,j,rfl⟩ := im_iff.mp i
    exact (ht_ev m dc (Tm.const (α := Unit) (h ())) (Tm.const (t _ w j))).closed v h
  apply Boundary.Rel.iff_of (P := fun v : Option Unit → Z =>
    ∃ i ∈ omegaZ, ev (v (some ())) i = v none)
  · apply ht_ex t (Tm.const w)
    exact (ht_ev m dc (Tm.var (some (some ()))) (Tm.var none)).eq (Tm.var (some none))
  exact fun _ _ => im_iff.symm

end
end VerificationMaster.Goldberg
