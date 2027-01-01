import Goldberg.HCRules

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

def validList (N : Z) := ∀ x ∈ roster N, ∀ i ∈ x, i ∈ omegaZ

theorem validList_iff (m : ModelsZF D) (a : N ∈ D) :
    validList N ↔ roster N ⊆ Cantor D :=
  ⟨fun h _ i => mem_powers.mpr ⟨m.trans _ ((roster_fn m).val a) i,fun _ => h _ i _⟩,
    fun h _ i _ j => (mem_powers.mp (h i)).2 j⟩

def localBody (D : Z) (E : Z → Z → Z → Prop) (v : Fin 7 → Z) :=
  v 0 = v 2 ∧
  validList (left (v 4)) ∧
  right (v 4) ⊆ prod (roster (left (v 4))) (roster (left (v 4))) ∧
  E (v 0) (left (v 4)) (right (v 4)) ∧
  v 1 ∈ roster (left (v 6)) ∧
  (validList (left (v 5)) → roster (left (v 5)) ⊆ roster (left (v 6))) ∧
  Preserves (left (v 4)) (right (v 4)) (left (v 6)) (right (v 6)) ∧
  markedCopies D (left (v 4)) (right (v 4)) (left (v 6)) (v 3)

def LocalRel (D : Z) (E : Z → Z → Z → Prop) :=
  Boundary.Rel (hereditary D) (fun v : Fin 3 → Z => E (v 0) (v 1) (v 2))

theorem ht_body (m : ModelsZF D) (dc : DC D) (e : LocalRel D E) :
    Boundary.Rel (hereditary D) (localBody D E) := by
  have t : (hereditary D).IsTransitive := objects_trans m m.omega_mem
  have w := omega_object m
  have s : Boundary.Rel (hereditary D) (fun v : Fin 7 → Z =>
      E (v 0) (left (v 4)) (right (v 4))) := by
    apply ((ht_left m dc).use (Tm.var (4 : Fin 7))).subst
      (P := fun v x => E (v 0) x (right (v 4)))
    apply ((ht_right m dc).use (Tm.var (some (4 : Fin 7)))).subst
      (P := fun v y => E (v (some 0)) (v none) y)
    exact Rel.lift e ![some (some 0),some none,none]
  unfold localBody validList
  have j := ht_preserves m dc (4 : Fin 7) 6
  have k := ht_copies m dc (4 : Fin 7) 6 3
  repeat' first | assumption | apply ht_all t | apply ht_product m dc | apply (ht_roster m dc).use | apply (ht_left m dc).use | apply (ht_right m dc).use | modelStep

end
end VerificationMaster.Goldberg
